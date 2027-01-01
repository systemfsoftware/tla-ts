import { dual } from 'effect/Function'
import { binary, MODULES, named, unary } from './builtins.js'
import type { Bind, Definition, Expr, Operator, Update } from './syntax.js'
import { applied, equal, fault, indexIn, isSet, itemsOf, keyOf, limit, mapOf, ok, plain, sequenceOf, setOf, show, text, truth, tuple } from './value.js'
import type { Fault, Order, Result, Text, Value } from './value.js'

/**
 * The last value of an expression, and the states it was read in. Each memo belongs to one use of a parameter or one reading of
 * a LET, whose names are fixed when it is made, so only the states can change its value.
 */
interface Memo {
  last: { readonly now: Partial; readonly next: Partial | undefined; readonly value: Value | Fault } | undefined
}

/** What a model gives a name: a value, or an expression read where the name is used. */
type Meaning =
  | { readonly kind: 'Held'; readonly value: Value }
  /** A definition of a LET. Its body may use every name of that LET, so the scope is known once all are read. */
  | { readonly kind: 'Written'; readonly definition: Definition; readonly group: { scope: Scope | undefined }; readonly old: Value | undefined; readonly memo: Memo }
  | { readonly kind: 'Passed'; readonly expr: Expr; readonly scope: Scope; readonly old: Value | undefined; readonly memo: Memo }

interface Scope {
  readonly name: string
  readonly meaning: Meaning
  readonly outer: Scope | undefined
}

/** One value for each variable, in the order the module declares them; a gap is a variable with no value yet. */
export type Partial = ReadonlyArray<Value | undefined>

export interface Model {
  readonly order: Order
  readonly variables: ReadonlyMap<string, number>
  readonly constants: ReadonlyMap<string, Value>
  readonly definitions: ReadonlyMap<string, Definition>
  /** The value of each definition that reads no state, once it has been read. */
  readonly fixed: Map<string, Value | Fault | undefined>
}

/** Where an expression is read: the names in reach, the state it is about, and the next state as far as it is known. */
export interface Setting {
  readonly model: Model
  readonly scope: Scope | undefined
  readonly now: Partial
  readonly next: Partial | undefined
  /** What `@` stands for where the expression is written. */
  readonly old: Value | undefined
  /** What the innermost EXCEPT being read would give `@`. */
  readonly near: Value | undefined
  /** How many definitions are being read inside one another. */
  readonly depth: number
}

/** A model that recurses deeper than this is taken to recurse without end. */
const DEEPEST = 5_000

/** The fault for a definition read inside itself too many times. */
export const tooDeep = (setting: Setting): Fault | undefined =>
  setting.depth > DEEPEST ? limit('a definition uses itself more than 5000 times over') : undefined

const STANDARD: ReadonlySet<string> = new Set(['STRING', ...[...MODULES.values()].flatMap((module) => [...module.names.keys()])])

export const meaningOf: {
  (scope: Scope | undefined): (name: string) => Meaning | undefined
  (name: string, scope: Scope | undefined): Meaning | undefined
} = dual(2, (name: string, scope: Scope | undefined): Meaning | undefined => {
  let here = scope
  while (here !== undefined) {
    if (here.name === name) return here.meaning
    here = here.outer
  }
  return undefined
})

const holding = (setting: Setting, name: string, value: Value): Setting => ({
  ...setting,
  scope: { name, meaning: { kind: 'Held', value }, outer: setting.scope },
})

/** The setting inside a definition, with its parameters standing for the arguments it was given. */
export const entering: {
  (found: Found, args: ReadonlyArray<Expr>): (setting: Setting) => Setting
  (setting: Setting, found: Found, args: ReadonlyArray<Expr>): Setting
} = dual(3, (setting: Setting, found: Found, args: ReadonlyArray<Expr>): Setting => {
  let inner = found.scope
  for (const [index, { name }] of found.definition.params.entries()) {
    const expr = args[index]
    if (expr !== undefined) {
      inner = { name, meaning: { kind: 'Passed', expr, scope: setting.scope ?? ROOT, old: setting.old, memo: { last: undefined } }, outer: inner }
    }
  }
  return { ...setting, scope: inner, old: found.old, depth: setting.depth + 1 }
})

/** The outermost scope. Its name is none that a module can write. */
const ROOT: Scope = { name: '', meaning: { kind: 'Held', value: truth(false) }, outer: undefined }

export const withDefinitions: {
  (definitions: ReadonlyArray<Definition>): (setting: Setting) => Setting
  (setting: Setting, definitions: ReadonlyArray<Definition>): Setting
} = dual(2, (setting: Setting, definitions: ReadonlyArray<Definition>): Setting => {
  const group: { scope: Scope | undefined } = { scope: undefined }
  let scope = setting.scope ?? ROOT
  for (const definition of definitions) {
    scope = { name: definition.name, meaning: { kind: 'Written', definition, group, old: setting.old, memo: { last: undefined } }, outer: scope }
  }
  group.scope = scope
  return { ...setting, scope }
})

interface Found {
  readonly definition: Definition
  readonly scope: Scope | undefined
  /** What `@` stands for where the definition is written. */
  readonly old: Value | undefined
}

/** The definition a name stands for, and the scope its body is read in. */
export const definitionOf: {
  (name: string): (setting: Setting) => Found | undefined
  (setting: Setting, name: string): Found | undefined
} = dual(2, (setting: Setting, name: string): Found | undefined => {
  const meaning = meaningOf(name, setting.scope)
  if (meaning?.kind === 'Written') return { definition: meaning.definition, scope: meaning.group.scope, old: meaning.old }
  const definition = meaning === undefined ? setting.model.definitions.get(name) : undefined
  return definition === undefined ? undefined : { definition, scope: undefined, old: undefined }
})

type Callable = Found | { readonly op: Operator } | { readonly standard: string }

/** The operator that `expr` names, where an operator is passed on. */
export const callableOf: {
  (setting: Setting): (expr: Expr) => Callable | undefined
  (expr: Expr, setting: Setting): Callable | undefined
} = dual(2, (expr: Expr, setting: Setting): Callable | undefined => {
  if (expr.kind === 'Lambda') return { definition: expr.definition, scope: setting.scope, old: setting.old }
  if (expr.kind === 'Symbol') return { op: expr.op }
  if (expr.kind !== 'Name') return undefined
  const meaning = meaningOf(expr.name, setting.scope)
  if (meaning?.kind === 'Passed') return callableOf(meaning.expr, passedFrom(setting, meaning))
  return definitionOf(setting, expr.name) ?? (STANDARD.has(expr.name) ? { standard: expr.name } : undefined)
})

/** The setting where a passed expression was written. */
export const passedFrom: {
  (meaning: Extract<Meaning, { kind: 'Passed' }>): (setting: Setting) => Setting
  (setting: Setting, meaning: Extract<Meaning, { kind: 'Passed' }>): Setting
} = dual(2, (setting: Setting, meaning: Extract<Meaning, { kind: 'Passed' }>): Setting => ({ ...setting, scope: meaning.scope, old: meaning.old, near: meaning.old }))

/** Calls an operator that was passed on, with values for its arguments. */
const called = (expr: Expr, values: ReadonlyArray<Value>, setting: Setting): Value | Fault => {
  const callable = callableOf(expr, setting)
  if (callable === undefined) return fault('an operator was expected')
  if ('standard' in callable) return named(callable.standard, values)
  if ('op' in callable) {
    const [a, b] = values
    return a === undefined || b === undefined ? fault(`${callable.op} needs two arguments`) : binary(callable.op, a, b)
  }
  let scope = callable.scope
  for (const [index, { name }] of callable.definition.params.entries()) {
    const value = values[index]
    if (value !== undefined) scope = { name, meaning: { kind: 'Held', value }, outer: scope }
  }
  return tooDeep(setting) ?? evaluate(callable.definition.body, { ...setting, scope, old: callable.old, depth: setting.depth + 1 })
}

/** The value for these two states, read again only when one of them is another than last time. */
const remembered = (memo: Memo, setting: Setting, read: () => Value | Fault): Value | Fault => {
  if (memo.last !== undefined && memo.last.now === setting.now && memo.last.next === setting.next) return memo.last.value
  const value = read()
  memo.last = { now: setting.now, next: setting.next, value }
  return value
}

const bodyValue = (found: Found, args: ReadonlyArray<Expr>, setting: Setting): Value | Fault => {
  const inner = entering(setting, found, args)
  const { definition } = found
  const { body } = definition
  const deep = tooDeep(inner)
  if (deep !== undefined) return deep
  return definition.self && body.kind === 'Function' ? functionOf(body.binds, body.value, inner, definition.name) : evaluate(body, inner)
}

const nameValue = (expr: Extract<Expr, { kind: 'Name' }>, setting: Setting): Value | Fault => {
  const { model } = setting
  const meaning = meaningOf(expr.name, setting.scope)
  switch (meaning?.kind) {
    case 'Held':
      return meaning.value
    case 'Passed': {
      if (expr.args.length === 0) {
        return remembered(meaning.memo, setting, () => evaluate(meaning.expr, passedFrom(setting, meaning)))
      }
      const callable = callableOf(meaning.expr, passedFrom(setting, meaning))
      if (callable !== undefined && 'definition' in callable) return bodyValue(callable, expr.args, setting)
      const values = evaluateAll(expr.args, setting, evaluate)
      return values.kind === 'Fault' ? values : called(meaning.expr, values.value, passedFrom(setting, meaning))
    }
    case 'Written': {
      const found = { definition: meaning.definition, scope: meaning.group.scope, old: meaning.old }
      // A definition without parameters is a value of the place that writes it, and so is `@` in it. The names and the `@` of
      // that place never change for this LET, so its value depends on the two states alone.
      if (expr.args.length === 0) return remembered(meaning.memo, setting, () => bodyValue(found, [], { ...setting, near: meaning.old }))
      return bodyValue(found, expr.args, setting)
    }
    case undefined:
      break
  }
  const index = model.variables.get(expr.name)
  if (index !== undefined) return setting.now[index] ?? fault(`${expr.name} is read before it has a value`)
  const constant = model.constants.get(expr.name)
  if (constant !== undefined) return constant
  const definition = model.definitions.get(expr.name)
  if (definition !== undefined) {
    if (!model.fixed.has(expr.name)) return bodyValue({ definition, scope: undefined, old: undefined }, expr.args, setting)
    const before = model.fixed.get(expr.name)
    if (before !== undefined) return before
    const value = bodyValue({ definition, scope: undefined, old: undefined }, [], setting)
    model.fixed.set(expr.name, value)
    return value
  }
  const [first, second] = expr.args
  if (expr.name === 'SelectSeq' && first !== undefined && second !== undefined) return selected(first, second, setting)
  if (expr.name === 'SortSeq' && first !== undefined && second !== undefined) return ranked(first, second, setting)
  if (!STANDARD.has(expr.name)) return fault(`${expr.name} has no value`)
  const args = evaluateAll(expr.args, setting, evaluate)
  return args.kind === 'Fault' ? args : named(expr.name, args.value)
}

const asked = (by: Expr, values: ReadonlyArray<Value>, setting: Setting, where: string): Result<boolean> => {
  const held = called(by, values, setting)
  if (held.kind === 'Fault') return held
  return held.kind === 'Truth' ? ok(held.value) : fault(`${where} must be TRUE or FALSE, found ${show(held)}`)
}

const itemsIn = (of: Expr, setting: Setting, where: string): Result<ReadonlyArray<Value>> => {
  const value = evaluatePlain(of, setting)
  if (value.kind === 'Fault') return value
  const items = sequenceOf(value)
  return items === undefined ? fault(`${where} needs a sequence, found ${show(value)}`) : ok(items)
}

const selected = (of: Expr, by: Expr, setting: Setting): Value | Fault => {
  const items = itemsIn(of, setting, 'SelectSeq')
  if (items.kind === 'Fault') return items
  const out: Array<Value> = []
  for (const item of items.value) {
    const keep = asked(by, [item], setting, 'the test of SelectSeq')
    if (keep.kind === 'Fault') return keep
    if (keep.value) out.push(item)
  }
  return tuple(out)
}

/** Puts each item before the last ones it comes before, as TLC does. */
const ranked = (of: Expr, by: Expr, setting: Setting): Value | Fault => {
  const items = itemsIn(of, setting, 'SortSeq')
  if (items.kind === 'Fault') return items
  const out: Array<Value> = []
  for (const item of items.value) {
    let place = out.length
    while (place > 0) {
      const before = out[place - 1]
      if (before === undefined) break
      const first = asked(by, [item, before], setting, 'the order of SortSeq')
      if (first.kind === 'Fault') return first
      if (!first.value) break
      place -= 1
    }
    out.splice(place, 0, item)
  }
  return tuple(out)
}

/** The values of several expressions, or the first fault. */
const evaluateAll = (exprs: ReadonlyArray<Expr>, setting: Setting, read: (expr: Expr, setting: Setting) => Value | Fault): Result<ReadonlyArray<Value>> => {
  const values: Array<Value> = []
  for (const expr of exprs) {
    const value = read(expr, setting)
    if (value.kind === 'Fault') return value
    values.push(value)
  }
  return ok(values)
}

/** The value of an expression with every set written out, as it must be to be held in a set, a function or a state. */
export const evaluatePlain: {
  (setting: Setting): (expr: Expr) => Value | Fault
  (expr: Expr, setting: Setting): Value | Fault
} = dual(2, (expr: Expr, setting: Setting): Value | Fault => {
  const value = evaluate(expr, setting)
  return value.kind === 'Fault' ? value : plain(value)
})

/** Whether a formula holds. Anything but a boolean is an error. */
export const holds: {
  (setting: Setting, where: string): (expr: Expr) => Result<boolean>
  (expr: Expr, setting: Setting, where: string): Result<boolean>
} = dual(3, (expr: Expr, setting: Setting, where: string): Result<boolean> => {
  const value = evaluate(expr, setting)
  if (value.kind === 'Fault') return value
  return value.kind === 'Truth' ? ok(value.value) : fault(`${where} must be TRUE or FALSE, found ${show(value)}`)
})

/** A place in a list of bound names that takes one item: one name, or a tuple of them. */
interface Slot {
  readonly names: ReadonlyArray<string>
  readonly tuple: boolean
  readonly set: Expr
}

const slotsIn = (binds: ReadonlyArray<Bind>): ReadonlyArray<Slot> =>
  binds.flatMap((bind) => bind.tuple ? [bind] : bind.names.map((name) => ({ names: [name], tuple: false, set: bind.set })))

const taking = (setting: Setting, slot: Slot, item: Value): Setting | Fault => {
  const [name] = slot.names
  if (!slot.tuple) return name === undefined ? setting : holding(setting, name, item)
  const parts = sequenceOf(item)
  if (parts?.length !== slot.names.length) return fault(`<<${slot.names.join(', ')}>> does not fit ${show(item)}`)
  let inner = setting
  for (const [index, part] of parts.entries()) inner = holding(inner, slot.names[index] ?? '', part)
  return inner
}

/**
 * Calls `visit` with every choice of the bound names until it answers. The first name moves fastest, as in TLC. `picked`
 * holds the item of each place.
 */
export const eachChoice: {
  <A>(setting: Setting, visit: (inner: Setting, picked: ReadonlyArray<Value>) => A | undefined): (binds: ReadonlyArray<Bind>) => A | Fault | undefined
  <A>(binds: ReadonlyArray<Bind>, setting: Setting, visit: (inner: Setting, picked: ReadonlyArray<Value>) => A | undefined): A | Fault | undefined
} = dual(3, <A>(
  binds: ReadonlyArray<Bind>,
  setting: Setting,
  visit: (inner: Setting, picked: ReadonlyArray<Value>) => A | undefined,
): A | Fault | undefined => {
  const slots = slotsIn(binds)
  const lists: Array<ReadonlyArray<Value>> = []
  for (const slot of slots) {
    const set = evaluate(slot.set, setting)
    if (set.kind === 'Fault') return set
    const items = itemsOf(set)
    if (items.kind === 'Fault') return items
    lists.push(items.value)
  }
  const from = (index: number, inner: Setting, picked: ReadonlyArray<Value>): A | Fault | undefined => {
    const slot = slots[index]
    if (slot === undefined) return visit(inner, picked)
    for (const item of lists[index] ?? []) {
      const taken = taking(inner, slot, item)
      const answer = 'model' in taken ? from(index - 1, taken, [item, ...picked]) : taken
      if (answer !== undefined) return answer
    }
    return undefined
  }
  return from(slots.length - 1, setting, [])
})

const quantified = (binds: ReadonlyArray<Bind>, body: Expr, setting: Setting, stopAt: boolean): Value | Fault => {
  const found = eachChoice(binds, setting, (inner): Value | Fault | undefined => {
    const held = holds(body, inner, 'the body of a quantifier')
    if (held.kind === 'Fault') return held
    return held.value === stopAt ? truth(stopAt) : undefined
  })
  return found ?? truth(!stopAt)
}

const logic = (expr: Extract<Expr, { kind: 'Op' }>, setting: Setting): Value | Fault | undefined => {
  if (expr.op === 'and' || expr.op === 'or') {
    const stopAt = expr.op === 'or'
    for (const part of expr.args) {
      const held = holds(part, setting, `each side of ${stopAt ? '\\/' : '/\\'}`)
      if (held.kind === 'Fault') return held
      if (held.value === stopAt) return truth(stopAt)
    }
    return truth(!stopAt)
  }
  const [a, b] = expr.args
  if (a === undefined) return undefined
  if (expr.op === 'not') {
    const held = holds(a, setting, 'the formula after ~')
    return held.kind === 'Fault' ? held : truth(!held.value)
  }
  if ((expr.op !== 'implies' && expr.op !== 'iff') || b === undefined) return undefined
  const left = holds(a, setting, `the left side of ${expr.op === 'iff' ? '<=>' : '=>'}`)
  if (left.kind === 'Fault') return left
  if (expr.op === 'implies' && !left.value) return truth(true)
  const right = holds(b, setting, `the right side of ${expr.op === 'iff' ? '<=>' : '=>'}`)
  if (right.kind === 'Fault') return right
  return truth(expr.op === 'implies' ? right.value : left.value === right.value)
}

const operated = (expr: Extract<Expr, { kind: 'Op' }>, setting: Setting): Value | Fault => {
  const decided = logic(expr, setting)
  if (decided !== undefined) return decided
  if (expr.op === 'product') {
    const parts = evaluateAll(expr.args, setting, evaluate)
    if (parts.kind === 'Fault') return parts
    return parts.value.every(isSet) ? { kind: 'Products', parts: parts.value } : fault(`\\X needs sets, found ${parts.value.map(show).join(' and ')}`)
  }
  const [a, b] = expr.args
  if (a === undefined) return fault('an operator needs an argument')
  const left = evaluate(a, setting)
  if (left.kind === 'Fault') return left
  if (b === undefined) return unary(expr.op, left)
  const right = evaluate(b, setting)
  return right.kind === 'Fault' ? right : binary(expr.op, left, right)
}

const updated = (of: Value, path: Update['path'], depth: number, value: Expr, setting: Setting): Value | Fault => {
  const step = path[depth]
  if (step === undefined) return evaluatePlain(value, { ...setting, old: of, near: of })
  if (of.kind !== 'Map') return fault(`EXCEPT needs a function, found ${show(of)}`)
  const at = step.kind === 'Field' ? text(step.field, setting.model.order) : evaluatePlain(step.index, setting)
  if (at.kind === 'Fault') return at
  const index = indexIn(of, at)
  if (index.kind === 'Fault') return index
  const held = of.range[index.value]
  // An argument outside the domain changes nothing, as in TLC.
  if (held === undefined) return of
  const inner = updated(held, path, depth + 1, value, setting)
  if (inner.kind === 'Fault') return inner
  return { kind: 'Map', domain: of.domain, range: of.range.map((old, place) => place === index.value ? inner : old) }
}

const excepted = (expr: Extract<Expr, { kind: 'Except' }>, setting: Setting): Value | Fault => {
  let found = evaluatePlain(expr.of, setting)
  for (const update of expr.updates) {
    if (found.kind === 'Fault') return found
    found = updated(found, update.path, 0, update.value, setting)
  }
  return found
}

/** One value as it is, and several as a tuple, which is how a function takes them. */
const together = (values: ReadonlyArray<Value>): Value => {
  const [only] = values
  return values.length === 1 && only !== undefined ? only : tuple(values)
}

/** The function of these bound names, as its rule. `self` is its name, if its body reads it. */
const functionOf = (binds: ReadonlyArray<Bind>, value: Expr, setting: Setting, self?: string): Value | Fault => {
  const slots = slotsIn(binds)
  const sets = evaluateAll(slots.map((slot) => slot.set), setting, evaluate)
  if (sets.kind === 'Fault') return sets
  const [only] = sets.value
  const wrong = sets.value.find((set) => !isSet(set))
  if (wrong !== undefined) return fault(`the domain of a function must be a set, found ${show(wrong)}`)
  const seen = new Map<string, Value | Fault>()
  const at = (item: Value): Value | Fault => {
    const key = keyOf(item)
    const before = seen.get(key)
    if (before !== undefined) return before
    const parts = slots.length === 1 ? [item] : sequenceOf(item) ?? []
    let inner = self === undefined ? setting : holding(setting, self, rule)
    for (const [index, slot] of slots.entries()) {
      const part = parts[index]
      const taken = part === undefined ? inner : taking(inner, slot, part)
      if (!('model' in taken)) return taken
      inner = taken
    }
    const held = tooDeep(inner) ?? evaluatePlain(value, { ...inner, depth: inner.depth + 1 })
    seen.set(key, held)
    return held
  }
  const rule: Value = { kind: 'Rule', domain: sets.value.length === 1 && only !== undefined ? only : { kind: 'Products', parts: sets.value }, at }
  return rule
}

const imageOf = (binds: ReadonlyArray<Bind>, value: Expr, setting: Setting): Value | Fault => {
  const items: Array<Value> = []
  const failed = eachChoice(binds, setting, (inner): Fault | undefined => {
    const item = evaluatePlain(value, inner)
    if (item.kind === 'Fault') return item
    items.push(item)
    return undefined
  })
  return failed ?? setOf(items)
}

/** The names of fields with their values. */
const fieldsWith = (fields: ReadonlyArray<readonly [string, Expr]>, values: ReadonlyArray<Value>, { model }: Setting): ReadonlyArray<readonly [Text, Value]> =>
  fields.flatMap(([field], index): ReadonlyArray<readonly [Text, Value]> => {
    const value = values[index]
    return value === undefined ? [] : [[text(field, model.order), value]]
  })

/** The arm of a CASE that applies. */
export const armOf: {
  (setting: Setting): (expr: Extract<Expr, { kind: 'Case' }>) => Result<Expr>
  (expr: Extract<Expr, { kind: 'Case' }>, setting: Setting): Result<Expr>
} = dual(2, (expr: Extract<Expr, { kind: 'Case' }>, setting: Setting): Result<Expr> => {
  for (const arm of expr.arms) {
    const held = holds(arm.when, setting, 'the condition of a CASE')
    if (held.kind === 'Fault') return held
    if (held.value) return ok(arm.result)
  }
  return expr.other === undefined ? fault('no condition of a CASE holds, and it has no OTHER') : ok(expr.other)
})

const chosen = (expr: Extract<Expr, { kind: 'Choose' }>, setting: Setting): Value | Fault => {
  const found = eachChoice([expr.bind], setting, (inner, picked): Value | Fault | undefined => {
    const held = holds(expr.body, inner, 'the body of a CHOOSE')
    if (held.kind === 'Fault') return held
    return held.value ? together(picked) : undefined
  })
  return found ?? fault('no value satisfies a CHOOSE')
}

const kept = (expr: Extract<Expr, { kind: 'Filter' }>, setting: Setting): Value | Fault => {
  const of = evaluate(expr.bind.set, setting)
  if (of.kind === 'Fault') return of
  const [slot] = slotsIn([expr.bind])
  if (slot !== undefined && isSet(of) && itemsOf(of).kind === 'Fault') {
    return {
      kind: 'Filtered',
      of,
      keep: (item) => {
        const inner = taking(setting, slot, item)
        return 'model' in inner ? holds(expr.keep, inner, 'the condition of a set') : inner
      },
    }
  }
  const items: Array<Value> = []
  const failed = eachChoice([expr.bind], setting, (inner, picked): Fault | undefined => {
    const held = holds(expr.keep, inner, 'the condition of a set')
    if (held.kind === 'Fault') return held
    if (held.value) items.push(together(picked))
    return undefined
  })
  return failed ?? { kind: 'Set', items }
}

/** The setting after the step, for reading a primed expression. */
export const after = (setting: Setting): Setting | Fault =>
  setting.next === undefined ? fault("a primed expression is read where there is no next state") : { ...setting, now: setting.next, next: undefined }

const unchanged = (of: Expr, setting: Setting): Value | Fault => {
  const later = after(setting)
  if ('kind' in later) return later
  const before = evaluate(of, setting)
  if (before.kind === 'Fault') return before
  const now = evaluate(of, later)
  if (now.kind === 'Fault') return now
  const same = equal(before, now)
  return same.kind === 'Fault' ? same : truth(same.value)
}

/** The value of an expression. It changes nothing and gives the same answer every time. */
export const evaluate: {
  (setting: Setting): (expr: Expr) => Value | Fault
  (expr: Expr, setting: Setting): Value | Fault
} = dual(2, (expr: Expr, setting: Setting): Value | Fault => {
  switch (expr.kind) {
    case 'Number':
      return { kind: 'Int', value: expr.value }
    case 'Text':
      return text(expr.value, setting.model.order)
    case 'Truth':
      return truth(expr.value)
    case 'Name':
      return nameValue(expr, setting)
    case 'Prime': {
      const later = after(setting)
      return 'kind' in later ? later : evaluate(expr.of, later)
    }
    case 'Op':
      return operated(expr, setting)
    case 'Apply': {
      const fn = evaluate(expr.fn, setting)
      if (fn.kind === 'Fault') return fn
      const args = evaluateAll(expr.args, setting, evaluatePlain)
      if (args.kind === 'Fault') return args
      const [only] = args.value
      return applied(fn, args.value.length === 1 && only !== undefined ? only : tuple(args.value))
    }
    case 'Field': {
      const record = evaluate(expr.of, setting)
      return record.kind === 'Fault' ? record : applied(record, text(expr.field, setting.model.order))
    }
    case 'Tuple': {
      const items = evaluateAll(expr.items, setting, evaluatePlain)
      return items.kind === 'Fault' ? items : tuple(items.value)
    }
    case 'Set': {
      const items = evaluateAll(expr.items, setting, evaluatePlain)
      return items.kind === 'Fault' ? items : setOf(items.value)
    }
    case 'Filter':
      return kept(expr, setting)
    case 'Image':
      return imageOf(expr.binds, expr.value, setting)
    case 'Function':
      return functionOf(expr.binds, expr.value, setting)
    case 'FunctionSet': {
      const domain = evaluate(expr.domain, setting)
      if (domain.kind === 'Fault') return domain
      const range = evaluate(expr.range, setting)
      if (range.kind === 'Fault') return range
      return isSet(domain) && isSet(range) ? { kind: 'Functions', domain, range } : fault(`[S -> T] needs two sets, found ${show(domain)} and ${show(range)}`)
    }
    case 'Record': {
      const values = evaluateAll(expr.fields.map(([, value]) => value), setting, evaluatePlain)
      return values.kind === 'Fault' ? values : mapOf(fieldsWith(expr.fields, values.value, setting))
    }
    case 'RecordSet': {
      const sets = evaluateAll(expr.fields.map(([, set]) => set), setting, evaluate)
      if (sets.kind === 'Fault') return sets
      if (!sets.value.every(isSet)) return fault('a set of records needs a set for each field')
      return { kind: 'Records', fields: fieldsWith(expr.fields, sets.value, setting) }
    }
    case 'Except':
      return excepted(expr, setting)
    case 'Old':
      // TLC reads `@` where the operator is used, and TLA+ where it is written. Where that differs, neither answer is safe.
      if (setting.old !== setting.near) return fault('@ in an operator that is used inside another EXCEPT')
      return setting.old ?? fault('@ has a value only inside EXCEPT')
    case 'Exists':
      return quantified(expr.binds, expr.body, setting, true)
    case 'Forall':
      return quantified(expr.binds, expr.body, setting, false)
    case 'Choose':
      return chosen(expr, setting)
    case 'If': {
      const test = holds(expr.test, setting, 'the condition of an IF')
      return test.kind === 'Fault' ? test : evaluate(test.value ? expr.yes : expr.no, setting)
    }
    case 'Case': {
      const arm = armOf(expr, setting)
      return arm.kind === 'Fault' ? arm : evaluate(arm.value, setting)
    }
    case 'Let':
      return evaluate(expr.body, withDefinitions(setting, expr.definitions))
    case 'Unchanged':
      return unchanged(expr.of, setting)
    case 'Square': {
      const same = unchanged(expr.of, setting)
      return same.kind === 'Fault' || (same.kind === 'Truth' && same.value) ? same : evaluate(expr.action, setting)
    }
    case 'Lambda':
    case 'Symbol':
      return fault('an operator is not a value')
    case 'Always':
    case 'Fair':
    case 'Later':
      return fault('a temporal formula has no value in one state')
  }
})
