import { dual } from 'effect/Function'
/**
 * The values of a model. A tuple, a sequence, a record and a function are all a `Map`, so that equality follows what a
 * value means and not how it was written. Sets and domains are sorted and hold each item once.
 */
export type Value =
  | { readonly kind: 'Int'; readonly value: number }
  /** `order` is the place of each name in the module, which is how TLC orders strings. */
  | { readonly kind: 'Text'; readonly value: string; readonly order: Order }
  | { readonly kind: 'Truth'; readonly value: boolean }
  /** `rank` is the place where the configuration names it first, which is how TLC orders model values. */
  | { readonly kind: 'Model'; readonly name: string; readonly rank: number }
  | { readonly kind: 'Set'; readonly items: ReadonlyArray<Value> }
  | { readonly kind: 'Map'; readonly domain: ReadonlyArray<Value>; readonly range: ReadonlyArray<Value> }
  | { readonly kind: 'Numbers'; readonly least: 0 | undefined }
  | { readonly kind: 'Strings' }
  | { readonly kind: 'Subsets'; readonly of: Value }
  | { readonly kind: 'Functions'; readonly domain: Value; readonly range: Value }
  | { readonly kind: 'Records'; readonly fields: ReadonlyArray<readonly [Text, Value]> }
  | { readonly kind: 'Products'; readonly parts: ReadonlyArray<Value> }
  | { readonly kind: 'Sequences'; readonly of: Value }
  | { readonly kind: 'Range'; readonly low: number; readonly high: number }
  /** Two sets joined, when one of them cannot be listed. */
  | { readonly kind: 'Joined'; readonly how: 'union' | 'intersect' | 'minus'; readonly left: Value; readonly right: Value }
  | { readonly kind: 'Filtered'; readonly of: Value; readonly keep: (item: Value) => Result<boolean> }
  /** A function kept as its rule. It reads the value for an argument when that is asked for, as TLC does. */
  | { readonly kind: 'Rule'; readonly domain: Value; readonly at: (item: Value) => Value | Fault }

export type Order = ReadonlyMap<string, number>
export type Text = Extract<Value, { kind: 'Text' }>

/** An error in the model itself: the checker stops and never calls the model correct. */
export interface Fault {
  readonly kind: 'Fault'
  readonly message: string
  /** Whether the model went past what this checker can hold. Then nothing is wrong with the model itself. */
  readonly limit?: true
}

export type Result<A> = { readonly kind: 'Ok'; readonly value: A } | Fault

export const fault = (message: string): Fault => ({ kind: 'Fault', message })
export const limit = (message: string): Fault => ({ kind: 'Fault', message, limit: true })
export const ok = <A>(value: A): Result<A> => ({ kind: 'Ok', value })

export const truth = (value: boolean): Value => ({ kind: 'Truth', value })
export const text: {
  (order: Order): (value: string) => Text
  (value: string, order: Order): Text
} = dual(2, (value: string, order: Order): Text => ({ kind: 'Text', value, order }))
export const EMPTY: Value = { kind: 'Set', items: [] }

/** TLC's numbers have 32 bits, and a sum past them is an error there. */
export const int: {
  (how: string): (value: number) => Value | Fault
  (value: number, how: string): Value | Fault
} = dual(2, (value: number, how: string): Value | Fault =>
  value >= -2147483648 && value <= 2147483647 ? { kind: 'Int', value } : fault(`overflow when computing ${how}`))

const counted = (value: number): Value => ({ kind: 'Int', value })

/** The sequence that holds `items` in order. */
export const tuple = (items: ReadonlyArray<Value>): Value => ({
  kind: 'Map',
  domain: items.map((_, index) => counted(index + 1)),
  range: items,
})

/** The items of a sequence, or nothing when `value` is not one. */
export const sequenceOf = (value: Value): ReadonlyArray<Value> | undefined =>
  value.kind === 'Map' && value.domain.every((at, index) => at.kind === 'Int' && at.value === index + 1)
    ? value.range
    : undefined

export const isSet = (value: Value): boolean =>
  value.kind !== 'Int' && value.kind !== 'Text' && value.kind !== 'Truth' && value.kind !== 'Model' && value.kind !== 'Map' && value.kind !== 'Rule'

const quoted = (value: string): string => `"${value.replaceAll('\\', '\\\\').replaceAll('"', '\\"').replaceAll('\n', '\\n')}"`

const isName = (value: Value): value is Extract<Value, { kind: 'Text' }> =>
  value.kind === 'Text' && /^[A-Za-z_][A-Za-z0-9_]*$/.test(value.value)

const JOINS = { union: '\\cup', intersect: '\\cap', minus: '\\' } as const

/** A value as a module would write it. */
export const show = (value: Value): string => {
  switch (value.kind) {
    case 'Int':
      return String(value.value)
    case 'Text':
      return quoted(value.value)
    case 'Truth':
      return value.value ? 'TRUE' : 'FALSE'
    case 'Model':
      return value.name
    case 'Set':
      return `{${value.items.map(show).join(', ')}}`
    case 'Map': {
      const items = sequenceOf(value)
      if (items !== undefined) return `<<${items.map(show).join(', ')}>>`
      if (value.domain.every(isName)) {
        return `[${value.domain.map((at, index) => `${isName(at) ? at.value : ''} |-> ${showAt(value.range, index)}`).join(', ')}]`
      }
      return `(${value.domain.map((at, index) => `${show(at)} :> ${showAt(value.range, index)}`).join(' @@ ')})`
    }
    case 'Numbers':
      return value.least === 0 ? 'Nat' : 'Int'
    case 'Strings':
      return 'STRING'
    case 'Range':
      return `${value.low}..${value.high}`
    case 'Joined':
      return `(${show(value.left)} ${JOINS[value.how]} ${show(value.right)})`
    case 'Filtered':
      return `{x \\in ${show(value.of)} : ...}`
    case 'Rule':
      return `[x \\in ${show(value.domain)} |-> ...]`
    case 'Subsets':
      return `SUBSET ${show(value.of)}`
    case 'Functions':
      return `[${show(value.domain)} -> ${show(value.range)}]`
    case 'Records':
      return `[${value.fields.map(([field, set]) => `${field.value}: ${show(set)}`).join(', ')}]`
    case 'Products':
      return value.parts.map(show).join(' \\X ')
    case 'Sequences':
      return `Seq(${show(value.of)})`
  }
}

const showAt = (values: ReadonlyArray<Value>, index: number): string => {
  const value = values[index]
  return value === undefined ? '' : show(value)
}

/**
 * The full text of a value that holds no set described by a rule. Every length is written out, so no two different
 * values share a text.
 */
export const keyOf = (value: Value): string => {
  switch (value.kind) {
    case 'Int':
      return `i${value.value};`
    case 'Text':
      return `s${value.value.length}:${value.value}`
    case 'Truth':
      return value.value ? 't' : 'f'
    case 'Model':
      return `m${value.name.length}:${value.name}`
    case 'Set':
      return `S${value.items.length}(${value.items.map(keyOf).join('')})`
    case 'Map':
      return `M${value.domain.length}(${value.domain.map(keyOf).join('')}|${value.range.map(keyOf).join('')})`
    case 'Numbers':
    case 'Strings':
    case 'Range':
    case 'Joined':
    case 'Filtered':
    case 'Subsets':
    case 'Functions':
    case 'Records':
    case 'Products':
    case 'Sequences':
    case 'Rule':
      return `?${show(value)}`
  }
}

const noun = (value: Value): string => {
  switch (value.kind) {
    case 'Int':
      return 'the number'
    case 'Text':
      return 'the string'
    case 'Truth':
      return 'the boolean'
    case 'Model':
      return 'the model value'
    case 'Map':
    case 'Rule':
      return 'the function'
    case 'Set':
    case 'Numbers':
    case 'Strings':
    case 'Range':
    case 'Joined':
    case 'Filtered':
    case 'Subsets':
    case 'Functions':
    case 'Records':
    case 'Products':
    case 'Sequences':
      return 'the set'
  }
}

/** `t_a` is a model value of type `t`. */
const typeOf = (value: Value): string | undefined => value.kind === 'Model' && /^[A-Za-z0-9]_./.test(value.name) ? value.name.charAt(0) : undefined

/** Whether a model value with a type meets a value of another type. TLC calls that an error, to catch mistakes. */
const foreign = (a: Value, b: Value): boolean => {
  const left = typeOf(a)
  const right = typeOf(b)
  return left === undefined ? right !== undefined && a.kind !== 'Model' : right === undefined ? b.kind !== 'Model' : left !== right
}

const unlike = (a: Value, b: Value): Fault => fault(`cannot compare ${noun(a)} ${show(a)} with ${noun(b)} ${show(b)}`)

const orderAll = (a: ReadonlyArray<Value>, b: ReadonlyArray<Value>): Result<number> => {
  for (const [index, left] of a.entries()) {
    const right = b[index]
    if (right === undefined) return ok(1)
    const order = compare(left, right)
    if (order.kind === 'Fault' || order.value !== 0) return order
  }
  return ok(0)
}

const sign = (a: string | number, b: string | number): Result<number> => ok(a < b ? -1 : a > b ? 1 : 0)

/** Strings by their place in the module, and strings that are not written there last, by their letters. */
const byOrder = (a: Text, b: Text): Result<number> => {
  const left = a.order.get(a.value) ?? Infinity
  const right = b.order.get(b.value) ?? Infinity
  return left === right ? sign(a.value, b.value) : sign(left, right)
}

/**
 * The order TLC sorts by: shorter first, then item by item. Both values are plain, with no set described by a rule. Values
 * of different kinds have no order, and a model value comes before every other kind.
 */
const compare = (a: Value, b: Value): Result<number> => {
  if (a.kind === 'Model' || b.kind === 'Model') {
    if (foreign(a, b)) return unlike(a, b)
    return a.kind !== 'Model' ? ok(1) : b.kind !== 'Model' ? ok(-1) : sign(a.rank, b.rank)
  }
  if (a.kind === 'Int' && b.kind === 'Int') return sign(a.value, b.value)
  if (a.kind === 'Text' && b.kind === 'Text') return byOrder(a, b)
  if (a.kind === 'Truth' && b.kind === 'Truth') return sign(Number(a.value), Number(b.value))
  if (a.kind === 'Set' && b.kind === 'Set') {
    return a.items.length === b.items.length ? orderAll(a.items, b.items) : sign(a.items.length, b.items.length)
  }
  if (a.kind === 'Map' && b.kind === 'Map') {
    if (a.domain.length !== b.domain.length) return sign(a.domain.length, b.domain.length)
    // An argument and its value, then the next argument and its value.
    const pairs = (map: Extract<Value, { kind: 'Map' }>): ReadonlyArray<Value> => map.domain.flatMap((at, index) => [at, map.range[index] ?? at])
    return orderAll(pairs(a), pairs(b))
  }
  return unlike(a, b)
}

const merged = (a: ReadonlyArray<Value>, b: ReadonlyArray<Value>): Result<ReadonlyArray<Value>> => {
  const out: Array<Value> = []
  let left = 0
  let right = 0
  for (;;) {
    const x = a[left]
    const y = b[right]
    if (x === undefined) return ok([...out, ...b.slice(right)])
    if (y === undefined) return ok([...out, ...a.slice(left)])
    const order = compare(x, y)
    if (order.kind === 'Fault') return order
    out.push(order.value <= 0 ? x : y)
    if (order.value <= 0) left += 1
    if (order.value >= 0) right += 1
  }
}

const sorted = (items: ReadonlyArray<Value>): Result<ReadonlyArray<Value>> => {
  if (items.length < 2) return ok(items)
  const middle = items.length >> 1
  const left = sorted(items.slice(0, middle))
  if (left.kind === 'Fault') return left
  const right = sorted(items.slice(middle))
  return right.kind === 'Fault' ? right : merged(left.value, right.value)
}

/** The set of `items`, each of them plain. */
export const setOf = (items: ReadonlyArray<Value>): Value | Fault => {
  const all = sorted(items)
  return all.kind === 'Fault' ? all : { kind: 'Set', items: all.value }
}

/** The function that gives `pairs`. The first pair for an argument wins. */
export const mapOf = (pairs: ReadonlyArray<readonly [Value, Value]>): Value | Fault => {
  const domain = setOf(pairs.map(([at]) => at))
  if (domain.kind === 'Fault') return domain
  if (domain.kind !== 'Set') return fault('a domain must be a set')
  const byKey = new Map([...pairs].reverse().map(([at, value]) => [keyOf(at), value]))
  return { kind: 'Map', domain: domain.items, range: domain.items.flatMap((at) => byKey.get(keyOf(at)) ?? []) }
}

const MOST = 1_000_000

/** Every way to take one item from each list. The last list moves fastest, so sorted lists give sorted rows. */
const choices = (parts: ReadonlyArray<ReadonlyArray<Value>>): Result<ReadonlyArray<ReadonlyArray<Value>>> => {
  const count = parts.reduce((product, part) => product * part.length, 1)
  if (count > MOST) return limit(`a set of ${count} values is too large to list`)
  let rows: ReadonlyArray<ReadonlyArray<Value>> = [[]]
  for (const part of parts) rows = rows.flatMap((row) => part.map((item) => [...row, item]))
  return ok(rows)
}

const listAll = (sets: ReadonlyArray<Value>): Result<ReadonlyArray<ReadonlyArray<Value>>> => {
  const lists: Array<ReadonlyArray<Value>> = []
  for (const set of sets) {
    const items = itemsOf(set)
    if (items.kind === 'Fault') return items
    lists.push(items.value)
  }
  return ok(lists)
}

/** The subsets of sorted items, already in order: by size, then item by item. */
const subsets = (items: ReadonlyArray<Value>): Result<ReadonlyArray<Value>> => {
  if (items.length > 20) return limit(`the subsets of a set of ${items.length} are too many to list`)
  const out: Array<Value> = []
  const grow = (from: number, missing: number, held: ReadonlyArray<Value>): void => {
    if (missing === 0) {
      out.push({ kind: 'Set', items: held })
      return
    }
    for (let index = from; index <= items.length - missing; index += 1) {
      const item = items[index]
      if (item !== undefined) grow(index + 1, missing - 1, [...held, item])
    }
  }
  for (let size = 0; size <= items.length; size += 1) grow(0, size, [])
  return ok(out)
}

const selectFrom = (items: ReadonlyArray<Value>, keep: (item: Value) => Result<boolean>): Result<ReadonlyArray<Value>> => {
  const out: Array<Value> = []
  for (const item of items) {
    const kept = keep(item)
    if (kept.kind === 'Fault') return kept
    if (kept.value) out.push(item)
  }
  return ok(out)
}

const opposite = (found: Result<boolean>): Result<boolean> => found.kind === 'Fault' ? found : ok(!found.value)

const joinedItems = ({ how, left, right }: Extract<Value, { kind: 'Joined' }>): Result<ReadonlyArray<Value>> => {
  const items = itemsOf(left)
  if (how === 'intersect' && items.kind === 'Fault') {
    const others = itemsOf(right)
    return others.kind === 'Fault' ? others : selectFrom(others.value, (item) => member(item, left))
  }
  if (items.kind === 'Fault') return items
  if (how === 'intersect') return selectFrom(items.value, (item) => member(item, right))
  if (how === 'minus') return selectFrom(items.value, (item) => opposite(member(item, right)))
  const others = itemsOf(right)
  return others.kind === 'Fault' ? others : sorted([...items.value, ...others.value])
}

/** Two sets joined: as a list when that can be, and else as a rule that membership can still be asked of. */
export const joined = ({ how, left, right }: { readonly how: 'union' | 'intersect' | 'minus'; readonly left: Value; readonly right: Value }): Value | Fault => {
  if (!isSet(left) || !isSet(right)) return fault(`${JOINS[how]} needs two sets, found ${show(left)} and ${show(right)}`)
  // TLC asks the set that is written out first, so `"none" \in Nat \cup {"none"}` holds.
  const isTurned = how !== 'minus' && isListed(right) && !isListed(left)
  const rule: Value = isTurned ? { kind: 'Joined', how, left: right, right: left } : { kind: 'Joined', how, left, right }
  const items = joinedItems(rule)
  if (items.kind === 'Ok') return { kind: 'Set', items: items.value }
  return isListed(left) && isListed(right) ? items : rule
}

/** Whether a set is written out already, so that a fault from it is about its items and not about its size. */
const isListed = (set: Value): boolean => set.kind === 'Set'

/** Every item of a set, in order. */
export const itemsOf = (set: Value): Result<ReadonlyArray<Value>> => {
  switch (set.kind) {
    case 'Set':
      return ok(set.items)
    case 'Subsets': {
      const items = itemsOf(set.of)
      return items.kind === 'Fault' ? items : subsets(items.value)
    }
    case 'Functions': {
      const domain = itemsOf(set.domain)
      if (domain.kind === 'Fault') return domain
      const range = itemsOf(set.range)
      if (range.kind === 'Fault') return range
      const rows = choices(domain.value.map(() => range.value))
      return rows.kind === 'Fault' ? rows : ok(rows.value.map((range) => ({ kind: 'Map', domain: domain.value, range })))
    }
    case 'Records': {
      const names = mapOf(set.fields)
      if (names.kind !== 'Map') return fault('a set of records needs a set for each field')
      const lists = listAll(names.range)
      if (lists.kind === 'Fault') return lists
      const rows = choices(lists.value)
      return rows.kind === 'Fault' ? rows : ok(rows.value.map((range) => ({ kind: 'Map', domain: names.domain, range })))
    }
    case 'Products': {
      const lists = listAll(set.parts)
      if (lists.kind === 'Fault') return lists
      const rows = choices(lists.value)
      return rows.kind === 'Fault' ? rows : ok(rows.value.map(tuple))
    }
    case 'Range':
      return limit(`${show(set)} is too large to list`)
    case 'Joined':
      return joinedItems(set)
    case 'Filtered': {
      const items = itemsOf(set.of)
      return items.kind === 'Fault' ? items : selectFrom(items.value, set.keep)
    }
    case 'Numbers':
    case 'Strings':
    case 'Sequences':
      return fault(`${show(set)} has no end, so it cannot be listed`)
    case 'Int':
    case 'Text':
    case 'Truth':
    case 'Model':
    case 'Map':
    case 'Rule':
      return fault(`expected a set, found ${noun(set)} ${show(set)}`)
  }
}

const listed = (fn: Extract<Value, { kind: 'Rule' }>): Value | Fault => {
  const domain = itemsOf(fn.domain)
  if (domain.kind === 'Fault') return domain
  const range: Array<Value> = []
  for (const item of domain.value) {
    const value = fn.at(item)
    if (value.kind === 'Fault') return value
    range.push(value)
  }
  return { kind: 'Map', domain: domain.value, range }
}

/** The same value with every set or function described by a rule written out. */
export const plain = (value: Value): Value | Fault => {
  if (value.kind === 'Rule') return listed(value)
  if (!isSet(value) || value.kind === 'Set') return value
  const items = itemsOf(value)
  return items.kind === 'Fault' ? items : { kind: 'Set', items: items.value }
}

/** TLA+ equality. Values of different kinds are an error, as in TLC, and a model value equals only itself. */
export const equal: {
  (b: Value): (a: Value) => Result<boolean>
  (a: Value, b: Value): Result<boolean>
} = dual(2, (a: Value, b: Value): Result<boolean> => {
  if (a.kind === 'Model' || b.kind === 'Model') {
    return foreign(a, b) ? unlike(a, b) : ok(a.kind === 'Model' && b.kind === 'Model' && a.name === b.name)
  }
  if (a.kind === 'Rule' || b.kind === 'Rule') {
    const left = plain(a)
    if (left.kind === 'Fault') return left
    const right = plain(b)
    return right.kind === 'Fault' ? right : equal(left, right)
  }
  if (a.kind === 'Numbers' && b.kind === 'Numbers') return ok(a.least === b.least)
  if (isSet(a) && isSet(b)) {
    const left = itemsOf(a)
    if (left.kind === 'Fault') return left
    const right = itemsOf(b)
    if (right.kind === 'Fault') return right
    return equalAll(left.value, right.value)
  }
  if (a.kind === 'Map' && b.kind === 'Map') {
    const domains = equalAll(a.domain, b.domain)
    return domains.kind === 'Fault' || !domains.value ? domains : equalAll(a.range, b.range)
  }
  if ((a.kind === 'Int' && b.kind === 'Int') || (a.kind === 'Text' && b.kind === 'Text') || (a.kind === 'Truth' && b.kind === 'Truth')) {
    return ok(a.value === b.value)
  }
  return unlike(a, b)
})

const equalAll = (a: ReadonlyArray<Value>, b: ReadonlyArray<Value>): Result<boolean> => {
  if (a.length !== b.length) return ok(false)
  for (const [index, left] of a.entries()) {
    const right = b[index]
    if (right === undefined) return ok(false)
    const same = equal(left, right)
    if (same.kind === 'Fault' || !same.value) return same
  }
  return ok(true)
}

const everyMember = (items: ReadonlyArray<Value>, set: Value): Result<boolean> => {
  for (const item of items) {
    const inside = member(item, set)
    if (inside.kind === 'Fault' || !inside.value) return inside
  }
  return ok(true)
}

const misfit = (item: Value, set: Value): Result<boolean> =>
  item.kind === 'Model' && typeOf(item) === undefined ? ok(false) : fault(`cannot tell whether ${noun(item)} ${show(item)} is in ${show(set)}`)

/** Whether `item` is in `set`, without listing a set that a rule describes. */
export const member: {
  (set: Value): (given: Value) => Result<boolean>
  (given: Value, set: Value): Result<boolean>
} = dual(2, (given: Value, set: Value): Result<boolean> => {
  const item = given.kind === 'Rule' ? plain(given) : given
  if (item.kind === 'Fault') return item
  switch (set.kind) {
    case 'Set': {
      for (const candidate of set.items) {
        const same = equal(item, candidate)
        if (same.kind === 'Fault' || same.value) return same
      }
      return ok(false)
    }
    case 'Numbers':
      return item.kind === 'Int' ? ok(set.least === undefined || item.value >= 0) : misfit(item, set)
    case 'Strings':
      return item.kind === 'Text' ? ok(true) : misfit(item, set)
    case 'Range':
      return item.kind === 'Int' ? ok(item.value >= set.low && item.value <= set.high) : misfit(item, set)
    case 'Joined': {
      const left = member(item, set.left)
      if (left.kind === 'Fault' || left.value === (set.how === 'union')) return left
      const right = member(item, set.right)
      return set.how === 'minus' ? opposite(right) : right
    }
    case 'Filtered': {
      const inside = member(item, set.of)
      return inside.kind === 'Fault' || !inside.value ? inside : set.keep(item)
    }
    case 'Subsets': {
      if (!isSet(item)) return misfit(item, set)
      const items = itemsOf(item)
      return items.kind === 'Fault' ? items : everyMember(items.value, set.of)
    }
    case 'Functions': {
      if (item.kind !== 'Map') return misfit(item, set)
      const domain = equal({ kind: 'Set', items: item.domain }, set.domain)
      return domain.kind === 'Fault' || !domain.value ? domain : everyMember(item.range, set.range)
    }
    case 'Records': {
      if (item.kind !== 'Map') return misfit(item, set)
      const names = setOf(set.fields.map(([field]) => field))
      if (names.kind === 'Fault') return names
      const domain = equal({ kind: 'Set', items: item.domain }, names)
      if (domain.kind === 'Fault' || !domain.value) return domain
      for (const [field, values] of set.fields) {
        const held = applied(item, field)
        if (held.kind === 'Fault') return held
        const inside = member(held, values)
        if (inside.kind === 'Fault' || !inside.value) return inside
      }
      return ok(true)
    }
    case 'Products': {
      const items = sequenceOf(item)
      if (items === undefined) return misfit(item, set)
      if (items.length !== set.parts.length) return ok(false)
      for (const [index, part] of set.parts.entries()) {
        const held = items[index]
        if (held === undefined) return ok(false)
        const inside = member(held, part)
        if (inside.kind === 'Fault' || !inside.value) return inside
      }
      return ok(true)
    }
    case 'Sequences': {
      const items = sequenceOf(item)
      return items === undefined ? misfit(item, set) : everyMember(items, set.of)
    }
    case 'Int':
    case 'Text':
    case 'Truth':
    case 'Model':
    case 'Map':
    case 'Rule':
      return fault(`expected a set, found ${noun(set)} ${show(set)}`)
  }
})

/** Where `at` is in a function's domain, or -1. */
export const indexIn: {
  (at: Value): (fn: Extract<Value, { kind: 'Map' }>) => Result<number>
  (fn: Extract<Value, { kind: 'Map' }>, at: Value): Result<number>
} = dual(2, (fn: Extract<Value, { kind: 'Map' }>, at: Value): Result<number> => {
  for (const [index, candidate] of fn.domain.entries()) {
    const same = equal(at, candidate)
    if (same.kind === 'Fault') return same
    if (same.value) return ok(index)
  }
  return ok(-1)
})

/** `fn[at]`. */
export const applied: {
  (at: Value): (fn: Value) => Value | Fault
  (fn: Value, at: Value): Value | Fault
} = dual(2, (fn: Value, at: Value): Value | Fault => {
  if (fn.kind === 'Rule') {
    const inside = member(at, fn.domain)
    if (inside.kind === 'Fault') return inside
    return inside.value ? fn.at(at) : fault(`${show(at)} is not in the domain of ${show(fn)}`)
  }
  if (fn.kind !== 'Map') return fault(`cannot apply ${noun(fn)} ${show(fn)}`)
  const index = indexIn(fn, at)
  if (index.kind === 'Fault') return index
  return fn.range[index.value] ?? fault(`${show(at)} is not in the domain of ${show(fn)}`)
})
