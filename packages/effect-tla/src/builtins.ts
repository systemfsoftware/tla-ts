import { dual } from 'effect/Function'
import { EMPTY, equal, fault, int, isSet, itemsOf, joined, limit, mapOf, member, ok, plain, sequenceOf, setOf, show, text, truth, tuple } from './value.js'
import type { Fault, Result, Value } from './value.js'
import type { Operator } from './syntax.js'

/**
 * What each standard module adds: the names and the symbols. Each name lists its parameters. A number above 0 is for a
 * parameter that stands for an operator with that many arguments.
 */
export const MODULES: ReadonlyMap<string, { readonly names: ReadonlyMap<string, ReadonlyArray<number>>; readonly symbols: ReadonlyArray<Operator> }> = new Map([
  ['Naturals', { names: new Map([['Nat', []]]), symbols: ['plus', 'subtract', 'times', 'div', 'mod', 'power', 'range', 'lt', 'gt', 'le', 'ge'] }],
  ['Integers', { names: new Map([['Nat', []], ['Int', []]]), symbols: ['plus', 'subtract', 'negate', 'times', 'div', 'mod', 'power', 'range', 'lt', 'gt', 'le', 'ge'] }],
  ['Sequences', { names: new Map([['Seq', [0]], ['Len', [0]], ['Append', [0, 0]], ['Head', [0]], ['Tail', [0]], ['SubSeq', [0, 0, 0]], ['SelectSeq', [0, 1]]]), symbols: ['concat'] }],
  ['FiniteSets', { names: new Map([['Cardinality', [0]], ['IsFiniteSet', [0]]]), symbols: [] }],
  ['TLC', { names: new Map([['PrintT', [0]], ['Print', [0, 0]], ['Assert', [0, 0]], ['TLCEval', [0]], ['Permutations', [0]], ['SortSeq', [0, 2]]]), symbols: ['single', 'override'] }],
])

/** The words of each standard module in the order TLC meets them, and the modules it reads after them. Found by asking TLC. */
const WORDS: ReadonlyMap<string, { readonly words: string; readonly uses: ReadonlyArray<string> }> = new Map([
  ['Naturals', { words: 'Nat a b n', uses: [] }],
  ['Integers', { words: 'Int a', uses: ['Naturals'] }],
  ['Sequences', { words: 'Seq S n Nat Len s t i Append e Head Tail SubSeq m SelectSeq Test F', uses: ['Naturals'] }],
  ['FiniteSets', { words: 'IsFiniteSet S Cardinality x', uses: ['Naturals', 'Sequences'] }],
  ['TLC', { words: 'Print out val PrintT Assert JavaTime TLCGet i TLCSet v d x f g Permutations w SortSeq s Op p j', uses: ['Naturals', 'Sequences', 'FiniteSets'] }],
])

/** The words of these modules and of the ones they use, in the order TLC meets them. */
export const wordsOfModules = (extended: ReadonlyArray<string>): ReadonlyArray<string> => {
  const queue = new Set(extended)
  for (const name of queue) for (const used of WORDS.get(name)?.uses ?? []) queue.add(used)
  return [...queue].flatMap((name) => WORDS.get(name)?.words.split(' ') ?? [])
}

/** The symbols that need a standard module. */
export const IMPORTED: ReadonlySet<Operator> = new Set([...MODULES.values()].flatMap((module) => module.symbols))

const fromTruth = (found: Result<boolean>): Value | Fault => found.kind === 'Fault' ? found : truth(found.value)

const numbers = (symbol: string, a: Value, b: Value, make: (x: number, y: number) => Value | Fault): Value | Fault =>
  a.kind === 'Int' && b.kind === 'Int' ? make(a.value, b.value) : fault(`${symbol} needs two numbers, found ${show(a)} and ${show(b)}`)

const subsetOf = (a: Value, b: Value): Value | Fault => {
  const items = itemsOf(a)
  if (items.kind === 'Fault') return items
  if (!isSet(b)) return fault(`expected a set, found ${show(b)}`)
  for (const item of items.value) {
    const inside = member(item, b)
    if (inside.kind === 'Fault' || !inside.value) return fromTruth(inside)
  }
  return truth(true)
}

const concat = (first: Value, second: Value): Value | Fault => {
  const a = plain(first)
  if (a.kind === 'Fault') return a
  const b = plain(second)
  if (b.kind === 'Fault') return b
  if (a.kind === 'Text' && b.kind === 'Text') return text(a.value + b.value, a.order)
  const left = sequenceOf(a)
  const right = sequenceOf(b)
  return left === undefined || right === undefined ? fault(`\\o needs two sequences, found ${show(a)} and ${show(b)}`) : tuple([...left, ...right])
}

const range = (low: number, high: number): Value | Fault =>
  high - low >= 1_000_000
    ? { kind: 'Range', low, high }
    : { kind: 'Set', items: Array.from({ length: Math.max(0, high - low + 1) }, (_, index): Value => ({ kind: 'Int', value: low + index })) }

const pairsOf = (value: Value): ReadonlyArray<readonly [Value, Value]> | undefined =>
  value.kind === 'Map'
    ? value.domain.flatMap((at, index): ReadonlyArray<readonly [Value, Value]> => {
      const held = value.range[index]
      return held === undefined ? [] : [[at, held]]
    })
    : undefined

const override = (first: Value, second: Value): Value | Fault => {
  const a = plain(first)
  if (a.kind === 'Fault') return a
  const b = plain(second)
  if (b.kind === 'Fault') return b
  const left = pairsOf(a)
  const right = pairsOf(b)
  return left === undefined || right === undefined ? fault(`@@ needs two functions, found ${show(a)} and ${show(b)}`) : mapOf([...left, ...right])
}

const flatten = (set: Value): Value | Fault => {
  const sets = itemsOf(set)
  if (sets.kind === 'Fault') return sets
  const all: Array<Value> = []
  for (const inner of sets.value) {
    const items = itemsOf(inner)
    if (items.kind === 'Fault') return items
    for (const item of items.value) all.push(item)
  }
  return setOf(all)
}

const ordered = (symbol: string, a: Value, b: Value, holds: (order: number) => boolean): Value | Fault =>
  numbers(symbol, a, b, (x, y) => truth(holds(x - y)))

const inverted = (found: Result<boolean>): Value | Fault => found.kind === 'Fault' ? found : truth(!found.value)

const single = (a: Value, b: Value): Value | Fault => {
  const at = plain(a)
  if (at.kind === 'Fault') return at
  const held = plain(b)
  return held.kind === 'Fault' ? held : mapOf([[at, held]])
}

/** The domain of a function. TLC reads the whole function first when it can, so a fault in its body is a fault here too. */
const domainOf = (a: Value): Value | Fault => {
  if (a.kind === 'Rule' && itemsOf(a.domain).kind === 'Fault') return a.domain
  const whole = plain(a)
  if (whole.kind === 'Fault') return whole
  return whole.kind === 'Map' ? { kind: 'Set', items: whole.domain } : fault(`DOMAIN needs a function, found ${show(a)}`)
}

const everyFinite = (sets: ReadonlyArray<Value>): Result<boolean> => {
  for (const set of sets) {
    const finite = isFinite(set)
    if (finite.kind === 'Fault' || !finite.value) return finite
  }
  return ok(true)
}

/** Whether a set ends, as TLC answers it: a set built from an infinite one counts as infinite, and some it cannot tell. */
const isFinite = (set: Value): Result<boolean> => {
  switch (set.kind) {
    case 'Set':
    case 'Range':
      return ok(true)
    case 'Numbers':
    case 'Strings':
    case 'Sequences':
      return ok(false)
    case 'Subsets':
      return isFinite(set.of)
    case 'Functions':
      return everyFinite([set.domain, set.range])
    case 'Records':
      return everyFinite(set.fields.map(([, values]) => values))
    case 'Products':
      return everyFinite(set.parts)
    case 'Joined':
      return set.how === 'union' ? everyFinite([set.left, set.right]) : fault(`cannot tell whether ${show(set)} is finite`)
    case 'Filtered':
      return fault(`cannot tell whether ${show(set)} is finite`)
    case 'Int':
    case 'Text':
    case 'Truth':
    case 'Model':
    case 'Map':
    case 'Rule':
      return fault(`IsFiniteSet needs a set, found ${show(set)}`)
  }
}

const UNARY: ReadonlyMap<Operator, (a: Value) => Value | Fault> = new Map<Operator, (a: Value) => Value | Fault>([
  ['negate', (a) => a.kind === 'Int' ? int(-a.value, `-${show(a)}`) : fault(`- needs a number, found ${show(a)}`)],
  ['powerset', (a) => isSet(a) ? { kind: 'Subsets', of: a } : fault(`SUBSET needs a set, found ${show(a)}`)],
  ['flatten', flatten],
  ['domain', domainOf],
])

const BINARY: ReadonlyMap<Operator, (a: Value, b: Value) => Value | Fault> = new Map<Operator, (a: Value, b: Value) => Value | Fault>([
  ['eq', (a, b) => fromTruth(equal(a, b))],
  ['ne', (a, b) => inverted(equal(a, b))],
  ['in', (a, b) => fromTruth(member(a, b))],
  ['notin', (a, b) => inverted(member(a, b))],
  ['subseteq', subsetOf],
  ['union', (left, right) => joined({ how: 'union', left, right })],
  ['intersect', (left, right) => joined({ how: 'intersect', left, right })],
  ['minus', (left, right) => joined({ how: 'minus', left, right })],
  ['plus', (a, b) => numbers('+', a, b, (x, y) => int(x + y, `${x} + ${y}`))],
  ['subtract', (a, b) => numbers('-', a, b, (x, y) => int(x - y, `${x} - ${y}`))],
  ['times', (a, b) => numbers('*', a, b, (x, y) => int(x * y, `${x} * ${y}`))],
  ['div', (a, b) => numbers('\\div', a, b, (x, y) => y === 0 ? fault('division by zero') : int(Math.floor(x / y), `${x} \\div ${y}`))],
  ['mod', (a, b) => numbers('%', a, b, (x, y) => y <= 0 ? fault(`% needs a positive second number, found ${y}`) : int(((x % y) + y) % y, `${x} % ${y}`))],
  ['power', (a, b) => numbers('^', a, b, (x, y) => y < 0 || (x === 0 && y === 0) ? fault(`${x}^${y} has no value`) : int(x ** y, `${x}^${y}`))],
  ['range', (a, b) => numbers('..', a, b, range)],
  ['lt', (a, b) => ordered('<', a, b, (order) => order < 0)],
  ['gt', (a, b) => ordered('>', a, b, (order) => order > 0)],
  ['le', (a, b) => ordered('<=', a, b, (order) => order <= 0)],
  ['ge', (a, b) => ordered('>=', a, b, (order) => order >= 0)],
  ['concat', concat],
  ['single', single],
  ['override', override],
])

/** An operator of one argument. Logic is not here, because it does not always read its arguments. */
export const unary: {
  (a: Value): (op: Operator) => Value | Fault
  (op: Operator, a: Value): Value | Fault
} = dual(2, (op: Operator, a: Value): Value | Fault => UNARY.get(op)?.(a) ?? fault(`${op} is not an operator of one argument`))

/** An operator of two arguments. */
export const binary: {
  (a: Value, b: Value): (op: Operator) => Value | Fault
  (op: Operator, a: Value, b: Value): Value | Fault
} = dual(3, (op: Operator, a: Value, b: Value): Value | Fault => BINARY.get(op)?.(a, b) ?? fault(`${op} is not an operator of two arguments`))

const sequence = (name: string, value: Value | undefined, then: (items: ReadonlyArray<Value>) => Value | Fault): Value | Fault => {
  const items = value === undefined ? undefined : sequenceOf(value)
  return items === undefined ? fault(`${name} needs a sequence, found ${value === undefined ? 'nothing' : show(value)}`) : then(items)
}

const subSeq = (items: ReadonlyArray<Value>, from: Value | undefined, to: Value | undefined): Value | Fault => {
  if (from?.kind !== 'Int' || to?.kind !== 'Int') return fault('SubSeq needs two numbers')
  if (from.value > to.value) return tuple([])
  return from.value < 1 || to.value > items.length
    ? fault(`SubSeq from ${from.value} to ${to.value} is outside a sequence of ${items.length}`)
    : tuple(items.slice(from.value - 1, to.value))
}

/** Every one-to-one function from a set to itself. */
const permutations = (set: Value): Value | Fault => {
  const items = itemsOf(set)
  if (items.kind === 'Fault') return items
  if (items.value.length > 9) return limit(`the permutations of a set of ${items.value.length} are too many to list`)
  let rows: ReadonlyArray<ReadonlyArray<Value>> = [[]]
  for (const _item of items.value) rows = rows.flatMap((row) => items.value.filter((item) => !row.includes(item)).map((item) => [...row, item]))
  return setOf(rows.map((row) => ({ kind: 'Map', domain: items.value, range: row })))
}

/** Operators that read a set or a value as it is, without listing it. */
const WHOLE: ReadonlySet<string> = new Set(['Seq', 'Cardinality', 'IsFiniteSet', 'PrintT', 'Print', 'Assert', 'TLCEval', 'Permutations'])

/** An operator of a standard module. */
export const named: {
  (given: ReadonlyArray<Value>): (name: string) => Value | Fault
  (name: string, given: ReadonlyArray<Value>): Value | Fault
} = dual(2, (name: string, given: ReadonlyArray<Value>): Value | Fault => {
  const args: Array<Value> = []
  for (const value of given) {
    const arg = WHOLE.has(name) ? value : plain(value)
    if (arg.kind === 'Fault') return arg
    args.push(arg)
  }
  const [first, second, third] = args
  switch (name) {
    case 'STRING':
      return { kind: 'Strings' }
    case 'TLCEval':
      return plain(first ?? EMPTY)
    case 'Permutations':
      return permutations(first ?? EMPTY)
    case 'Nat':
      return { kind: 'Numbers', least: 0 }
    case 'Int':
      return { kind: 'Numbers', least: undefined }
    case 'Seq':
      return first !== undefined && isSet(first) ? { kind: 'Sequences', of: first } : fault('Seq needs a set')
    case 'Len':
      return first?.kind === 'Text' ? int(first.value.length, 'Len') : sequence('Len', first, (items) => int(items.length, 'Len'))
    case 'Append':
      return sequence('Append', first, (items) => second === undefined ? fault('Append needs an item') : tuple([...items, second]))
    case 'Head':
      return sequence('Head', first, (items) => items[0] ?? fault('Head of the empty sequence has no value'))
    case 'Tail':
      return sequence('Tail', first, (items) => items.length === 0 ? fault('Tail of the empty sequence has no value') : tuple(items.slice(1)))
    case 'SubSeq':
      return sequence('SubSeq', first, (items) => subSeq(items, second, third))
    case 'Cardinality': {
      if (first?.kind === 'Range') return int(first.high - first.low + 1, 'Cardinality')
      const items = itemsOf(first ?? EMPTY)
      return items.kind === 'Fault' ? items : int(items.value.length, 'Cardinality')
    }
    case 'IsFiniteSet':
      return fromTruth(isFinite(first ?? EMPTY))
    // Nothing is printed: a check reports through its result alone.
    case 'PrintT':
      return truth(true)
    case 'Print':
      return second ?? fault('Print needs a value')
    case 'Assert':
      return first?.kind === 'Truth' && first.value ? first : fault(`an assertion fails: ${second === undefined ? '' : show(second)}`)
    default:
      return fault(`${name} is not a standard operator`)
  }
})
