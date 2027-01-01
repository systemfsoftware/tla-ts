import type { Place, Read } from './syntax.js'

export type Token = {
  readonly kind: 'Word' | 'Number' | 'Text' | 'Symbol' | 'Line' | 'Close' | 'End'
  readonly text: string
  readonly at: Place
}

// Longest first, so that `<=>` is never read as `<=` and `>`.
const SYMBOLS: ReadonlyArray<string> = [
  '(+)', '(-)', '(.)', '(/)', '::=', '<=>', '|->', '-+->', '...', '>>_', '=>', '==', '=<', '<=', '>=', '/=', '/\\', '\\/', '<<', '>>', '<>', '[]', ']_',
  '~>', '->', '<-', '..', ':>', '<:', ':=', '@@', '::', '||', '|-', '|=', '-|', '=|', '^+', '^*', '^#', '**', '++', '--', '%%',
  '##', '$$', '&&', '!!', '??', '//', '^^', '#', '~', '-', '+', '*', '/', '^', '%', "'", '[', ']', '{', '}', '(', ')', ',',
  ':', '.', '!', '@', '=', '<', '>', '|', '&', '$', '\\', '_',
]

const WORD = /[A-Za-z0-9_]*[A-Za-z0-9][A-Za-z0-9_]*/y
const NAMED = /\\[A-Za-z]+/y
const DASHES = /-{4,}/y
const EQUALS = /={4,}/y

const matchAt = (pattern: RegExp, source: string, at: number): string | undefined => {
  pattern.lastIndex = at
  return pattern.exec(source)?.[0]
}

/** The end of the comment that starts at `at`, or -1 when nothing closes it. */
const commentEnd = (source: string, at: number): number => {
  let depth = 0
  let here = at
  while (here < source.length) {
    if (source.startsWith('(*', here)) {
      depth += 1
      here += 2
    } else if (source.startsWith('*)', here)) {
      depth -= 1
      here += 2
      if (depth === 0) return here
    } else {
      here += 1
    }
  }
  return -1
}

const ESCAPES: Readonly<Record<string, string>> = { '"': '"', '\\': '\\', n: '\n', t: '\t', r: '\r', f: '\f' }

const readText = (source: string, at: number): { readonly value: string; readonly end: number } | undefined => {
  let value = ''
  let here = at + 1
  while (here < source.length) {
    const char = source.charAt(here)
    if (char === '"') return { value, end: here + 1 }
    if (char === '\n') return undefined
    if (char === '\\') {
      const escaped = ESCAPES[source.charAt(here + 1)]
      if (escaped === undefined) return undefined
      value += escaped
      here += 2
    } else {
      value += char
      here += 1
    }
  }
  return undefined
}

/** The tokens of one module, from its opening line to its closing one. Text around the module is not read. */
export const tokensOf = (source: string): Read<ReadonlyArray<Token>> => {
  const opening = /-{4,}[ \t]*MODULE\b/.exec(source)
  if (opening === null) {
    return { kind: 'Refused', why: { kind: 'Syntax', message: 'this is not a TLA+ module: no line "---- MODULE name ----" opens one', at: { line: 1, column: 1 } } }
  }
  const tokens: Array<Token> = []
  let line = source.slice(0, opening.index).split('\n').length
  let lineStart = source.lastIndexOf('\n', opening.index - 1) + 1
  let at = opening.index
  const place = (): Place => ({ line, column: at - lineStart + 1 })
  const refuse = (message: string): Read<never> => ({ kind: 'Refused', why: { kind: 'Syntax', message, at: place() } })
  const push = (kind: Token['kind'], text: string, length: number): void => {
    tokens.push({ kind, text, at: place() })
    at += length
  }
  while (at < source.length) {
    const char = source.charAt(at)
    if (char === '\n') {
      at += 1
      line += 1
      lineStart = at
    } else if (char === ' ' || char === '\r') {
      at += 1
    } else if (char === '\t') {
      // A list is read by its columns, and a tab has no agreed width.
      return { kind: 'Refused', why: { kind: 'Unsupported', feature: 'a tab character', at: place() } }
    } else if (source.startsWith('\\*', at)) {
      const end = source.indexOf('\n', at)
      at = end === -1 ? source.length : end
    } else if (source.startsWith('(*', at)) {
      const end = commentEnd(source, at)
      if (end === -1) return refuse('this comment is never closed')
      const skipped = source.slice(at, end)
      const breaks = skipped.split('\n').length - 1
      if (breaks > 0) {
        line += breaks
        lineStart = at + skipped.lastIndexOf('\n') + 1
      }
      at = end
    } else if (char === '"') {
      const text = readText(source, at)
      if (text === undefined) return refuse('this string is never closed, or holds an unknown escape')
      push('Text', text.value, text.end - at)
    } else {
      const dashes = matchAt(DASHES, source, at)
      const equals = matchAt(EQUALS, source, at)
      const word = matchAt(WORD, source, at)
      const named = matchAt(NAMED, source, at)
      if (dashes !== undefined) push('Line', '----', dashes.length)
      else if (equals !== undefined) {
        push('Close', '====', equals.length)
        return { kind: 'Read', value: tokens }
      } else if (word !== undefined) push(/^[0-9]+$/.test(word) ? 'Number' : 'Word', word, word.length)
      else if (named !== undefined) push('Symbol', named, named.length)
      else {
        const symbol = SYMBOLS.find((candidate) => source.startsWith(candidate, at))
        if (symbol === undefined) return refuse(`unexpected character "${char}"`)
        push('Symbol', symbol, symbol.length)
      }
    }
  }
  return refuse('the module is never closed with ====')
}
