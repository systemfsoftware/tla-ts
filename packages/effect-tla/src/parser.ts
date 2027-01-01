import { tokensOf, type Token } from './lexer.js'
import type { Arm, Bind, Definition, Expr, Level, Module, Operator, Param, Place, Read, Refusal, Statement, Step, Update } from './syntax.js'

interface Fixity {
  readonly op: Operator
  readonly low: number
  readonly high: number
  /** Whether `a op b op c` may be written without brackets. */
  readonly chains: boolean
}

const infix = (op: Operator, low: number, high: number, chains: boolean): Fixity => ({ op, low, high, chains })

const INFIX: ReadonlyMap<string, Fixity> = new Map([
  ['=>', infix('implies', 1, 1, false)],
  ['<=>', infix('iff', 2, 2, false)],
  ['\\equiv', infix('iff', 2, 2, false)],
  ['/\\', infix('and', 3, 3, true)],
  ['\\land', infix('and', 3, 3, true)],
  ['\\/', infix('or', 3, 3, true)],
  ['\\lor', infix('or', 3, 3, true)],
  ['=', infix('eq', 5, 5, false)],
  ['#', infix('ne', 5, 5, false)],
  ['/=', infix('ne', 5, 5, false)],
  ['\\in', infix('in', 5, 5, false)],
  ['\\notin', infix('notin', 5, 5, false)],
  ['\\subseteq', infix('subseteq', 5, 5, false)],
  ['<', infix('lt', 5, 5, false)],
  ['>', infix('gt', 5, 5, false)],
  ['<=', infix('le', 5, 5, false)],
  ['=<', infix('le', 5, 5, false)],
  ['\\leq', infix('le', 5, 5, false)],
  ['>=', infix('ge', 5, 5, false)],
  ['\\geq', infix('ge', 5, 5, false)],
  ['@@', infix('override', 6, 6, true)],
  [':>', infix('single', 7, 7, false)],
  ['\\cup', infix('union', 8, 8, true)],
  ['\\union', infix('union', 8, 8, true)],
  ['\\cap', infix('intersect', 8, 8, true)],
  ['\\intersect', infix('intersect', 8, 8, true)],
  ['\\', infix('minus', 8, 8, false)],
  ['..', infix('range', 9, 9, false)],
  ['+', infix('plus', 10, 10, true)],
  ['%', infix('mod', 10, 11, false)],
  ['\\X', infix('product', 10, 13, true)],
  ['\\times', infix('product', 10, 13, true)],
  ['-', infix('subtract', 11, 11, true)],
  ['*', infix('times', 13, 13, true)],
  ['\\div', infix('div', 13, 13, false)],
  ['\\o', infix('concat', 13, 13, true)],
  ['\\circ', infix('concat', 13, 13, true)],
  ['^', infix('power', 14, 14, false)],
])

const PREFIX: ReadonlyMap<string, Fixity> = new Map([
  ['~', infix('not', 4, 4, false)],
  ['\\lnot', infix('not', 4, 4, false)],
  ['\\neg', infix('not', 4, 4, false)],
  ['SUBSET', infix('powerset', 8, 8, false)],
  ['UNION', infix('flatten', 8, 8, false)],
  ['DOMAIN', infix('domain', 9, 9, false)],
  ['-', infix('negate', 12, 12, false)],
])

/** Prefixes that reach as far right as anything tighter than `/\`. */
const WIDE = { low: 4, high: 15, chains: false }

type Side = Pick<Fixity, 'low' | 'high' | 'chains'> & { readonly op?: Operator; readonly prefix?: true }

const LEADS: Side = { low: 2, high: 2, chains: false }

const later = (feature: string, level: Level, parts: ReadonlyArray<Expr>, at: Place): Expr => ({ kind: 'Later', feature, level, parts, at })

const KEYWORDS: ReadonlySet<string> = new Set([
  'ASSUME', 'ASSUMPTION', 'AXIOM', 'CASE', 'CHOOSE', 'CONSTANT', 'CONSTANTS', 'DOMAIN', 'ELSE', 'ENABLED', 'EXCEPT', 'EXTENDS',
  'IF', 'IN', 'INSTANCE', 'LET', 'LOCAL', 'MODULE', 'OTHER', 'SUBSET', 'THEN', 'THEOREM', 'UNCHANGED', 'UNION', 'VARIABLE',
  'VARIABLES', 'WITH', 'LAMBDA', 'RECURSIVE', 'LEMMA', 'COROLLARY', 'PROPOSITION', 'STRING', 'TRUE', 'FALSE', 'BOOLEAN', 'BY', 'OBVIOUS',
  'OMITTED', 'PROOF', 'USE', 'HIDE', 'QED',
])

const TEMPORAL: ReadonlySet<string> = new Set(['-+->', '\\EE', '\\AA', '\\cdot'])

const ASSUMING: ReadonlySet<string> = new Set(['ASSUME', 'ASSUMPTION', 'AXIOM'])

const PROVING: ReadonlySet<string> = new Set(['THEOREM', 'LEMMA', 'COROLLARY', 'PROPOSITION'])

const PROOFS: ReadonlySet<string> = new Set(['BY', 'OBVIOUS', 'OMITTED', 'PROOF', 'USE', 'HIDE'])

const wordsOf = (tokens: ReadonlyArray<Token>): Module['words'] => {
  const texts = (kind: Token['kind']): ReadonlyArray<string> => tokens.filter((token) => token.kind === kind).map((token) => token.text)
  return { names: texts('Word'), strings: texts('Text') }
}

/** The bound name or names of `x \in S`, read first as a formula. */
const bindOf = (formula: Expr): Bind | undefined => {
  if (formula.kind !== 'Op' || formula.op !== 'in') return undefined
  const [left, set] = formula.args
  if (left === undefined || set === undefined) return undefined
  if (left.kind === 'Name' && left.args.length === 0) return { names: [left.name], tuple: false, set }
  if (left.kind !== 'Tuple' || left.items.length === 0) return undefined
  const names = left.items.flatMap((item) => item.kind === 'Name' && item.args.length === 0 ? [item.name] : [])
  return names.length === left.items.length ? { names, tuple: true, set } : undefined
}

/** Reads one module. The first refusal is kept, and from then on every token reads as the end, so that reading stops. */
const readerOf = (tokens: ReadonlyArray<Token>) => {
  let index = 0
  let refusal: Refusal | undefined = undefined
  /** The column of each list being read. A token at or left of the innermost one ends its item. */
  const fences: Array<number> = []

  const end: Token = { kind: 'End', text: 'the end', at: tokens[tokens.length - 1]?.at ?? { line: 1, column: 1 } }

  function raw(ahead = 0): Token {
    return refusal === undefined ? tokens[index + ahead] ?? end : end
  }

  function peek(ahead = 0): Token {
    const token = raw(ahead)
    const fence = fences[fences.length - 1]
    return fence !== undefined && token.at.column <= fence ? { kind: 'End', text: token.text, at: token.at } : token
  }

  function take(): Token {
    const token = peek()
    index += 1
    return token
  }

  function is(text: string, ahead = 0): boolean {
    const token = peek(ahead)
    return (token.kind === 'Symbol' || token.kind === 'Word') && token.text === text
  }

  function refuse(why: Refusal): void {
    refusal ??= why
  }

  function wrong(token: Token, wanted: string): void {
    refuse({ kind: 'Syntax', message: `expected ${wanted}, found "${token.text}"`, at: token.at })
  }

  function unsupported(feature: string, at: Place): Expr {
    refuse({ kind: 'Unsupported', feature, at })
    return { kind: 'Truth', value: false, at }
  }

  function expect(text: string): void {
    if (is(text)) index += 1
    else wrong(peek(), `"${text}"`)
  }

  function readName(): string {
    const token = take()
    if (token.kind !== 'Word' || KEYWORDS.has(token.text)) wrong(token, 'a name')
    return token.text
  }

  function separated<A>(item: () => A): ReadonlyArray<A> {
    const items = [item()]
    while (is(',')) {
      index += 1
      items.push(item())
    }
    return items
  }

  function module(): Read<Module> {
    const extended: Array<string> = []
    const constants: Array<Param> = []
    const variables: Array<string> = []
    const definitions: Array<Definition> = []
    const statements: Array<Statement> = []
    const recursive: Array<Param> = []
    index += 1
    expect('MODULE')
    const name = readName()
    if (raw().kind === 'Line') index += 1
    else wrong(raw(), '----')
    while (refusal === undefined && raw().kind !== 'Close') {
      const token = raw()
      if (token.kind === 'Line') index += 1
      else if (token.text === 'EXTENDS') {
        index += 1
        extended.push(...separated(() => readName()))
      } else if (token.text === 'CONSTANT' || token.text === 'CONSTANTS') {
        index += 1
        constants.push(...separated(() => param()))
      } else if (token.text === 'VARIABLE' || token.text === 'VARIABLES') {
        index += 1
        variables.push(...separated(() => readName()))
      } else if (ASSUMING.has(token.text)) {
        index += 1
        statements.push({ name: title(), formula: expr(), assumed: true, after: definitions.length })
      } else if (PROVING.has(token.text)) {
        index += 1
        const name = title()
        if (is('ASSUME')) unsupported('ASSUME inside a theorem', token.at)
        statements.push({ name, formula: expr(), assumed: false, after: definitions.length })
      } else if (token.text === 'RECURSIVE') {
        index += 1
        recursive.push(...separated(() => param()))
      } else if (token.text === 'LOCAL') index += 1
      else if (token.text === 'INSTANCE') {
        // A standard module has no parameters, so an instance of it is the same as extending it.
        index += 1
        extended.push(readName())
        if (is('WITH')) unsupported('INSTANCE with replaced names', token.at)
      } else if (token.text === 'MODULE') unsupported('a module inside a module', token.at)
      else if (PROOFS.has(token.text)) unsupported('a proof', token.at)
      else definitions.push(definition())
    }
    return refusal === undefined
      ? { kind: 'Read', value: { name, extended, constants, variables, definitions, statements, recursive, words: wordsOf(tokens) } }
      : { kind: 'Refused', why: refusal }
  }

  /** A parameter, as `x`, or as `Op(_, _)` when it stands for an operator. */
  function param(): Param {
    if (peek().kind === 'Symbol') unsupported('a parameter that is an operator symbol', peek().at)
    const name = readName()
    if (!is('(')) return { name, count: 0 }
    index += 1
    const holes = separated(() => expect('_'))
    expect(')')
    return { name, count: holes.length }
  }

  function definition(): Definition {
    const at = peek().at
    const name = readName()
    const params: Array<Param> = []
    if (is('(')) {
      index += 1
      params.push(...separated(() => param()))
      expect(')')
    } else if (is('[')) {
      index += 1
      const binds = readBinds()
      expect(']')
      expect('==')
      return { name, params, body: { kind: 'Function', binds, value: expr(), at }, self: true, at }
    } else if (!is('==')) {
      const next = peek()
      if (next.kind === 'Symbol') unsupported('a definition of an operator symbol', at)
    }
    expect('==')
    if (is('INSTANCE')) unsupported('a named instance', peek().at)
    return { name, params, body: expr(), self: false, at }
  }

  function readBinds(): ReadonlyArray<Bind> {
    return separated(() => readBind())
  }

  function readBind(): Bind {
    const tuple = is('<<')
    if (tuple) index += 1
    const names = separated(() => readName())
    if (tuple) expect('>>')
    expect('\\in')
    return { names, tuple, set: expr() }
  }

  /** Whether names and commas up to `\in` come next, with or without the brackets of a tuple. */
  function atBinds(): boolean {
    const tuple = is('<<')
    let ahead = tuple ? 1 : 0
    while (peek(ahead).kind === 'Word' && is(',', ahead + 1)) ahead += 2
    return peek(ahead).kind === 'Word' && (tuple ? is('>>', ahead + 1) && is('\\in', ahead + 2) : is('\\in', ahead + 1))
  }

  /** Whether a name defined with no parameters comes next, as in `Name ==`. */
  function title(): string | undefined {
    if (peek().kind !== 'Word' || !is('==', 1)) return undefined
    const name = readName()
    index += 1
    return name
  }

  /** Reads an expression that stands to the right of `left`, up to the first operator that binds no tighter. */
  function expr(left?: Side): Expr {
    let found = operand()
    // `a \X b \X c` is one set of triples, and not a set of pairs that hold pairs.
    let product: ReadonlyArray<Expr> = []
    while (refusal === undefined) {
      const token = peek()
      if (token.kind !== 'Symbol') return found
      if (token.text === '::') return unsupported('a label', token.at)
      if (TEMPORAL.has(token.text)) return unsupported(`the temporal operator ${token.text}`, token.at)
      const fixity = token.text === '~>' ? LEADS : INFIX.get(token.text)
      if (fixity === undefined) {
        if (token.text === '/' || token.text.startsWith('\\') || token.text.startsWith('(') && token.text.length > 1) return unsupported(`the operator ${token.text}`, token.at)
        return found
      }
      if (left !== undefined) {
        if (fixity.high < left.low) return found
        // `SUBSET S \ T` is `(SUBSET S) \ T`: a prefix gives way to an operator that binds the same.
        if (left.prefix === true && fixity.low === left.low && fixity.high === left.high) return found
        if (fixity.low <= left.high) {
          if (left.op === fixity.op && fixity.chains) return found
          refuse({ kind: 'Syntax', message: `"${token.text}" needs brackets here`, at: token.at })
          return found
        }
      }
      index += 1
      const right = expr(fixity)
      if (fixity.op === undefined) {
        found = later('the temporal operator ~>', 3, [found, right], token.at)
        continue
      }
      product = fixity.op === 'product' ? [...(product.length === 0 ? [found] : product), right] : []
      found = { kind: 'Op', op: fixity.op, args: product.length === 0 ? [found, right] : product, at: token.at }
    }
    return found
  }

  function operand(): Expr {
    const token = peek()
    if (token.text === '/\\' || token.text === '\\/') return list(token)
    const prefix = token.kind === 'End' || token.kind === 'Text' ? undefined : PREFIX.get(token.text)
    if (prefix !== undefined) {
      index += 1
      return { kind: 'Op', op: prefix.op, args: [expr({ ...prefix, prefix: true })], at: token.at }
    }
    if (is('UNCHANGED')) {
      index += 1
      return { kind: 'Unchanged', of: expr(WIDE), at: token.at }
    }
    if (is('[]')) {
      index += 1
      return { kind: 'Always', of: expr(WIDE), at: token.at }
    }
    if (is('<>')) {
      index += 1
      return later('the temporal operator <>', 3, [expr(WIDE)], token.at)
    }
    if (is('ENABLED')) {
      index += 1
      return later('ENABLED', 1, [expr(WIDE)], token.at)
    }
    return postfix(primary())
  }

  function list(bullet: Token): Expr {
    const items: Array<Expr> = []
    const column = bullet.at.column
    while (raw().text === bullet.text && raw().kind === 'Symbol' && raw().at.column === column) {
      index += 1
      fences.push(column)
      items.push(expr())
      fences.pop()
      if (refusal !== undefined || peek().kind === 'End') break
    }
    return { kind: 'Op', op: bullet.text === '/\\' ? 'and' : 'or', args: items, at: bullet.at }
  }

  function postfix(start: Expr): Expr {
    let found = start
    while (refusal === undefined) {
      const token = peek()
      if (is("'")) {
        index += 1
        found = { kind: 'Prime', of: found, at: token.at }
      } else if (is('[')) {
        index += 1
        const args = separated(() => expr())
        expect(']')
        found = { kind: 'Apply', fn: found, args, at: token.at }
      } else if (is('.')) {
        index += 1
        found = { kind: 'Field', of: found, field: fieldName(), at: token.at }
      } else if (is('!')) {
        return unsupported('a name from an instance', token.at)
      } else {
        return found
      }
    }
    return found
  }

  function fieldName(): string {
    const token = take()
    if (token.kind !== 'Word') wrong(token, 'a field name')
    return token.text
  }

  function primary(): Expr {
    const token = take()
    const at = token.at
    if (token.kind === 'Number') return { kind: 'Number', value: Number(token.text), at }
    if (token.kind === 'Text') return { kind: 'Text', value: token.text, at }
    if (token.kind === 'Word') return word(token)
    if (token.kind === 'Symbol') return opened(token)
    wrong(token, 'an expression')
    return { kind: 'Truth', value: false, at }
  }

  function word(token: Token): Expr {
    const at = token.at
    switch (token.text) {
      case 'TRUE':
        return { kind: 'Truth', value: true, at }
      case 'FALSE':
        return { kind: 'Truth', value: false, at }
      case 'STRING':
        return { kind: 'Name', name: 'STRING', args: [], at }
      case 'BOOLEAN':
        return { kind: 'Set', items: [{ kind: 'Truth', value: false, at }, { kind: 'Truth', value: true, at }], at }
      case 'IF': {
        const test = expr()
        expect('THEN')
        const yes = expr()
        expect('ELSE')
        return { kind: 'If', test, yes, no: expr(), at }
      }
      case 'CASE':
        return cases(at)
      case 'LET': {
        const definitions: Array<Definition> = []
        const recursive: Array<Param> = []
        while (refusal === undefined && !is('IN')) {
          if (is('RECURSIVE')) {
            index += 1
            recursive.push(...separated(() => param()))
          } else definitions.push(definition())
        }
        expect('IN')
        return { kind: 'Let', definitions, recursive, body: expr(), at }
      }
      case 'CHOOSE': {
        if (!atBinds()) return unsupported('CHOOSE without a set', at)
        const bind = readBind()
        if (bind.names.length > 1 && !bind.tuple) wrong(token, 'one name after CHOOSE')
        expect(':')
        return { kind: 'Choose', bind, body: expr(), at }
      }
      case 'LAMBDA': {
        const params = separated(() => ({ name: readName(), count: 0 }))
        expect(':')
        return { kind: 'Lambda', definition: { name: 'LAMBDA', params, body: expr(), self: false, at }, at }
      }
      default:
        break
    }
    if (/^(WF|SF)_/.test(token.text)) {
      const name = token.text.slice(3)
      const of: Expr = name === '' ? primary() : { kind: 'Name', name, args: [], at }
      expect('(')
      const action = expr()
      expect(')')
      return { kind: 'Fair', parts: [of, action], at }
    }
    if (KEYWORDS.has(token.text)) {
      wrong(token, 'an expression')
    }
    if (!is('(')) return { kind: 'Name', name: token.text, args: [], at }
    index += 1
    const args = separated(() => expr())
    expect(')')
    return { kind: 'Name', name: token.text, args, at }
  }

  function cases(at: Place): Expr {
    const arms: Array<Arm> = []
    while (refusal === undefined) {
      if (is('OTHER')) {
        index += 1
        expect('->')
        return { kind: 'Case', arms, other: expr(), at }
      }
      const when = expr()
      expect('->')
      arms.push({ when, result: expr() })
      if (!is('[]')) return { kind: 'Case', arms, other: undefined, at }
      index += 1
    }
    return { kind: 'Case', arms, other: undefined, at }
  }

  function opened(token: Token): Expr {
    const at = token.at
    switch (token.text) {
      case '(': {
        const inner = expr()
        expect(')')
        return inner
      }
      case '<<': {
        if (is('>>')) {
          index += 1
          return { kind: 'Tuple', items: [], at }
        }
        const items = separated(() => expr())
        const [action] = items
        if (is('>>_') && items.length === 1 && action !== undefined) {
          index += 1
          const same: Expr = { kind: 'Unchanged', of: subscript(), at }
          return { kind: 'Op', op: 'and', args: [action, { kind: 'Op', op: 'not', args: [same], at }], at }
        }
        expect('>>')
        return { kind: 'Tuple', items, at }
      }
      case '{':
        return braces(at)
      case '[':
        return brackets(at)
      case '@':
        return { kind: 'Old', at }
      case '\\E':
      case '\\exists':
      case '\\A':
      case '\\forall': {
        if (!atBinds()) return unsupported('a quantifier without a set', at)
        const binds = readBinds()
        expect(':')
        const body = expr()
        return token.text === '\\E' || token.text === '\\exists'
          ? { kind: 'Exists', binds, body, at }
          : { kind: 'Forall', binds, body, at }
      }
      default:
        if (TEMPORAL.has(token.text)) return unsupported(`the temporal operator ${token.text}`, at)
        {
          const symbol = INFIX.get(token.text)
          if (symbol !== undefined && (is(',') || is(')'))) return { kind: 'Symbol', op: symbol.op, at }
        }
        wrong(token, 'an expression')
        return { kind: 'Truth', value: false, at }
    }
  }

  /** What `[A]_v` and `<<A>>_v` put after the line: a name or something in brackets, never a call. */
  function subscript(): Expr {
    const token = take()
    if (token.kind === 'Word' && !KEYWORDS.has(token.text)) return { kind: 'Name', name: token.text, args: [], at: token.at }
    if (token.kind === 'Symbol' && (token.text === '<<' || token.text === '(' || token.text === '[' || token.text === '{')) return opened(token)
    wrong(token, 'a name or a tuple after "_"')
    return { kind: 'Truth', value: false, at: token.at }
  }

  function braces(at: Place): Expr {
    if (is('}')) {
      index += 1
      return { kind: 'Set', items: [], at }
    }
    const first = expr()
    if (is(':')) {
      index += 1
      const bind = bindOf(first)
      if (bind !== undefined) {
        const keep = expr()
        expect('}')
        return { kind: 'Filter', bind, keep, at }
      }
      const binds = readBinds()
      expect('}')
      return { kind: 'Image', binds, value: first, at }
    }
    const items = [first]
    while (is(',')) {
      index += 1
      items.push(expr())
    }
    expect('}')
    return { kind: 'Set', items, at }
  }

  function readFields(mark: string): ReadonlyArray<readonly [string, Expr]> {
    const fields = separated((): readonly [string, Expr] => {
      const field = fieldName()
      expect(mark)
      return [field, expr()]
    })
    expect(']')
    return fields
  }

  function brackets(at: Place): Expr {
    if (peek().kind === 'Word' && is('|->', 1)) return { kind: 'Record', fields: readFields('|->'), at }
    if (peek().kind === 'Word' && is(':', 1)) return { kind: 'RecordSet', fields: readFields(':'), at }
    if (atBinds()) {
      const back = index
      const binds = readBinds()
      if (is('|->') || refusal !== undefined) {
        expect('|->')
        const value = expr()
        expect(']')
        return { kind: 'Function', binds, value, at }
      }
      index = back
    }
    const first = expr()
    if (is('EXCEPT')) {
      index += 1
      const updates = separated(() => update())
      expect(']')
      return { kind: 'Except', of: first, updates, at }
    }
    if (is('->')) {
      index += 1
      const range = expr()
      expect(']')
      return { kind: 'FunctionSet', domain: first, range, at }
    }
    expect(']_')
    return { kind: 'Square', action: first, of: subscript(), at }
  }

  function update(): Update {
    expect('!')
    const path: Array<Step> = []
    while (refusal === undefined && !is('=')) {
      if (is('.')) {
        index += 1
        path.push({ kind: 'Field', field: fieldName() })
      } else {
        const at = peek().at
        expect('[')
        const args = separated(() => expr())
        expect(']')
        const only = args.length === 1 ? args[0] : undefined
        path.push({ kind: 'Index', index: only ?? { kind: 'Tuple', items: args, at } })
      }
    }
    expect('=')
    return { path, value: expr() }
  }

  return { module }
}

export const parseModule = (source: string): Read<Module> => {
  const tokens = tokensOf(source)
  return tokens.kind === 'Refused' ? tokens : readerOf(tokens.value).module()
}
