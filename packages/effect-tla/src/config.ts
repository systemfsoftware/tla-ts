import type { Place, Read, Refusal } from './syntax.js'
import { setOf, text, truth } from './value.js'
import type { Order, Value } from './value.js'

/** What a configuration file asks for. */
export interface Config {
  readonly init: string | undefined
  readonly next: string | undefined
  readonly specification: string | undefined
  readonly invariants: ReadonlyArray<string>
  readonly properties: ReadonlyArray<string>
  readonly constants: ReadonlyMap<string, Value>
  /** Names that take the meaning of another definition. */
  readonly replaced: ReadonlyMap<string, string>
  readonly checkDeadlock: boolean
}

interface Piece {
  readonly text: string
  readonly at: Place
}

const ENTRIES: ReadonlySet<string> = new Set([
  'INIT', 'NEXT', 'SPECIFICATION', 'INVARIANT', 'INVARIANTS', 'PROPERTY', 'PROPERTIES', 'CONSTANT', 'CONSTANTS', 'CHECK_DEADLOCK',
])

const REFUSED: ReadonlySet<string> = new Set([
  'SYMMETRY', 'VIEW', 'CONSTRAINT', 'CONSTRAINTS', 'ACTION_CONSTRAINT', 'ACTION_CONSTRAINTS', 'ALIAS', 'POSTCONDITION', 'TYPE', 'TYPE_CONSTRAINT',
  '_PERIODIC', '_RL_REWARD',
])

const PIECE = /\s+|\\\*[^\n]*|\(\*[\s\S]*?\*\)|"[^"\n]*"|<-|-?[A-Za-z0-9_]+|[={},[\]]/y

const piecesOf = (source: string): Read<ReadonlyArray<Piece>> => {
  const pieces: Array<Piece> = []
  let at = 0
  let line = 1
  let lineStart = 0
  while (at < source.length) {
    PIECE.lastIndex = at
    const found = PIECE.exec(source)?.[0]
    const place = { line, column: at - lineStart + 1 }
    if (found === undefined) {
      return { kind: 'Refused', why: { kind: 'Unsupported', feature: `the character ${source.charAt(at)} in a configuration`, at: place } }
    }
    if (!/^(\s|\\\*|\(\*)/.test(found)) pieces.push({ text: found, at: place })
    const breaks = found.split('\n').length - 1
    if (breaks > 0) {
      line += breaks
      lineStart = at + found.lastIndexOf('\n') + 1
    }
    at += found.length
  }
  return { kind: 'Read', value: pieces }
}

const isName = (piece: Piece | undefined): boolean =>
  piece !== undefined && /^[A-Za-z0-9_]*[A-Za-z_][A-Za-z0-9_]*$/.test(piece.text) && !ENTRIES.has(piece.text) && !REFUSED.has(piece.text)

const readerOf = (pieces: ReadonlyArray<Piece>, order: Order) => {
  let index = 0
  let refusal: Refusal | undefined = undefined
  const ranks = new Map<string, number>()
  const last: Place = pieces[pieces.length - 1]?.at ?? { line: 1, column: 1 }

  function refuse(why: Refusal): void {
    refusal ??= why
  }

  const going = (): boolean => refusal === undefined

  function readName(): string {
    const piece = pieces[index]
    if (piece === undefined || !isName(piece)) {
      refuse({ kind: 'Syntax', message: `expected a name in the configuration, found "${piece?.text ?? 'the end'}"`, at: piece?.at ?? last })
      return ''
    }
    index += 1
    return piece.text
  }

  function readValue(): Value {
    const piece = pieces[index]
    index += 1
    if (piece === undefined) refuse({ kind: 'Syntax', message: 'a constant has no value', at: last })
    else if (/^-?[0-9]+$/.test(piece.text)) {
      const value = Number(piece.text)
      // TLC reads no number below 0 or above 32 bits in a configuration.
      if (value < 0 || value > 2147483647) refuse({ kind: 'Syntax', message: `the configuration cannot hold the number ${piece.text}`, at: piece.at })
      return { kind: 'Int', value }
    } else if (piece.text.startsWith('"')) return text(piece.text.slice(1, -1), order)
    else if (piece.text === 'TRUE' || piece.text === 'FALSE') return truth(piece.text === 'TRUE')
    else if (piece.text === '{') return readSet(piece)
    else if (isName(piece)) {
      const rank = ranks.get(piece.text) ?? ranks.size
      ranks.set(piece.text, rank)
      return { kind: 'Model', name: piece.text, rank }
    } else refuse({ kind: 'Syntax', message: `"${piece.text}" is not a value`, at: piece.at })
    return truth(false)
  }

  function readSet(open: Piece): Value {
    const items: Array<Value> = []
    while (going() && pieces[index]?.text !== '}') {
      items.push(readValue())
      if (pieces[index]?.text === ',') {
        index += 1
        if (pieces[index]?.text === '}') refuse({ kind: 'Syntax', message: 'a set in the configuration ends with a comma', at: open.at })
      } else if (pieces[index]?.text !== '}') refuse({ kind: 'Syntax', message: 'a set in the configuration is never closed', at: open.at })
    }
    index += 1
    const set = setOf(items)
    if (set.kind !== 'Fault') return set
    refuse({ kind: 'Syntax', message: set.message, at: open.at })
    return truth(false)
  }

  function config(): Read<Config> {
    const single = new Map<string, string>()
    const invariants: Array<string> = []
    const properties: Array<string> = []
    const constants = new Map<string, Value>()
    const replaced = new Map<string, string>()
    let checkDeadlock: boolean | undefined
    const once = (entry: Piece): void => {
      if (single.has(entry.text)) refuse({ kind: 'Syntax', message: `${entry.text} is given twice`, at: entry.at })
      single.set(entry.text, readName())
    }
    const many = (into: Array<string>): void => {
      while (going() && isName(pieces[index])) into.push(readName())
    }
    while (going() && index < pieces.length) {
      const entry = pieces[index] ?? { text: '', at: last }
      index += 1
      switch (entry.text) {
        case 'INIT':
        case 'NEXT':
        case 'SPECIFICATION':
          once(entry)
          break
        case 'INVARIANT':
        case 'INVARIANTS':
          many(invariants)
          break
        case 'PROPERTY':
        case 'PROPERTIES':
          many(properties)
          break
        case 'CHECK_DEADLOCK': {
          const answer = pieces[index]
          index += 1
          if (answer?.text !== 'TRUE' && answer?.text !== 'FALSE') {
            refuse({ kind: 'Syntax', message: 'CHECK_DEADLOCK needs TRUE or FALSE', at: entry.at })
          }
          if (checkDeadlock !== undefined) refuse({ kind: 'Syntax', message: 'CHECK_DEADLOCK is given twice', at: entry.at })
          checkDeadlock = answer?.text !== 'FALSE'
          break
        }
        case 'CONSTANT':
        case 'CONSTANTS':
          while (going() && isName(pieces[index])) {
            const at = pieces[index]?.at ?? last
            const name = readName()
            const mark = pieces[index]
            index += 1
            if (pieces[index]?.text === '[') refuse({ kind: 'Unsupported', feature: 'a value for a name inside another module', at })
            else if (mark?.text === '<-') {
              const by = readName()
              if (by === 'TRUE' || by === 'FALSE') refuse({ kind: 'Unsupported', feature: `${name} replaced by ${by}`, at })
              if (by === name || replaced.has(by) || [...replaced.values()].includes(name)) refuse({ kind: 'Syntax', message: `${by} replaces ${name} and is replaced itself`, at })
              replaced.set(name, by)
            }
            else if (mark?.text !== '=') refuse({ kind: 'Syntax', message: `${name} needs a value`, at })
            else constants.set(name, readValue())
          }
          break
        default:
          refuse(REFUSED.has(entry.text) || entry.text.startsWith('_')
            ? { kind: 'Unsupported', feature: `the configuration entry ${entry.text}`, at: entry.at }
            : { kind: 'Syntax', message: `"${entry.text}" is not a configuration entry`, at: entry.at })
      }
    }
    if (refusal !== undefined) return { kind: 'Refused', why: refusal }
    return {
      kind: 'Read',
      value: {
        init: single.get('INIT'),
        next: single.get('NEXT'),
        specification: single.get('SPECIFICATION'),
        invariants,
        properties,
        // A replacement wins over a value for the same name.
        constants: new Map([...constants].filter(([name]) => !replaced.has(name))),
        replaced,
        checkDeadlock: checkDeadlock ?? true,
      },
    }
  }

  return { config }
}

/** The strings of a configuration file, in the order it writes them. */
export const stringsIn = (source: string): ReadonlyArray<string> => {
  const pieces = piecesOf(source)
  return pieces.kind === 'Refused' ? [] : pieces.value.flatMap((piece) => piece.text.startsWith('"') ? [piece.text.slice(1, -1)] : [])
}

/** Reads a configuration file. `order` is the order of the strings of its module. */
export const parseConfig = ({ source, order }: { readonly source: string; readonly order: Order }): Read<Config> => {
  const pieces = piecesOf(source)
  return pieces.kind === 'Refused' ? pieces : readerOf(pieces.value, order).config()
}
