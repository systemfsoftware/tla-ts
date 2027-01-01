import { dual } from 'effect/Function'
import { armOf, eachChoice, callableOf, definitionOf, entering, evaluate, evaluatePlain, holds, meaningOf, passedFrom, tooDeep, withDefinitions } from './evaluate.js'
import type { Model, Partial, Setting } from './evaluate.js'
import type { Expr } from './syntax.js'
import { equal, fault, itemsOf } from './value.js'
import type { Fault, Result, Value } from './value.js'

/** A value for every variable. */
export type State = ReadonlyArray<Value>

/** What a visitor answers: nothing to go on, or a fault to stop. */
type Answer = Fault | undefined
type Visit = (setting: Setting) => Answer

/** Which state a formula gives values to: the first one, or the one after a step. */
type Target = 'now' | 'next'

/** The expression a name without arguments stands for, and the names in reach there. */
const openedName = (expr: Expr, setting: Setting): { readonly expr: Expr; readonly setting: Setting } | undefined => {
  if (expr.kind !== 'Name' || expr.args.length > 0) return undefined
  const meaning = meaningOf(expr.name, setting.scope)
  if (meaning?.kind === 'Passed') return { expr: meaning.expr, setting: passedFrom(setting, meaning) }
  const found = definitionOf(setting, expr.name)
  return found === undefined || found.definition.params.length > 0 ? undefined : { expr: found.definition.body, setting: { ...setting, scope: found.scope, old: found.old } }
}

/** The variable that `expr` is, itself or through the names that stand for it. */
const variableOf = (expr: Expr, setting: Setting): number | undefined => {
  const opened = openedName(expr, setting)
  if (opened !== undefined) return variableOf(opened.expr, opened.setting)
  return expr.kind === 'Name' && meaningOf(expr.name, setting.scope) === undefined ? setting.model.variables.get(expr.name) : undefined
}

const targetOf = (expr: Expr, setting: Setting, target: Target): number | undefined => {
  if (target === 'now') return variableOf(expr, setting)
  if (expr.kind === 'Prime') return variableOf(expr.of, setting)
  const opened = openedName(expr, setting)
  return opened === undefined ? undefined : targetOf(opened.expr, opened.setting, target)
}

const slotsOf = (setting: Setting, target: Target): Partial => (target === 'now' ? setting.now : setting.next) ?? []

const assigned = (setting: Setting, target: Target, index: number, value: Value): Setting => {
  const slots = slotsOf(setting, target).map((old, place) => place === index ? value : old)
  return target === 'now' ? { ...setting, now: slots } : { ...setting, next: slots }
}

const tested = (expr: Expr, setting: Setting, visit: Visit): Answer => {
  const held = holds(expr, setting, 'a formula that describes a step')
  if (held.kind === 'Fault') return held
  return held.value ? visit(setting) : undefined
}

/** `x' = value`: gives the variable its value, or tests it when it has one. */
const settle = (setting: Setting, target: Target, index: number, value: Value, visit: Visit): Answer => {
  const held = slotsOf(setting, target)[index]
  if (held === undefined) return visit(assigned(setting, target, index, value))
  const same = equal(held, value)
  if (same.kind === 'Fault') return same
  return same.value ? visit(setting) : undefined
}

const inOrder = (parts: ReadonlyArray<Expr>, from: number, setting: Setting, target: Target, visit: Visit): Answer => {
  const part = parts[from]
  return part === undefined ? visit(setting) : walk(part, setting, target, (inner) => inOrder(parts, from + 1, inner, target, visit))
}

const keep = (of: Expr, setting: Setting, visit: Visit): Answer => {
  if (of.kind === 'Tuple') {
    const each = (from: number, inner: Setting): Answer => {
      const item = of.items[from]
      return item === undefined ? visit(inner) : keep(item, inner, (later) => each(from + 1, later))
    }
    return each(0, setting)
  }
  const opened = openedName(of, setting)
  if (opened?.expr.kind === 'Number' || opened?.expr.kind === 'Text' || opened?.expr.kind === 'Truth') return fault('UNCHANGED needs something that can change')
  if (opened !== undefined) return keep(opened.expr, opened.setting, leaving(setting, visit))
  const index = variableOf(of, setting)
  if (index !== undefined) {
    const value = setting.now[index]
    return value === undefined ? fault('a variable is read before it has a value') : settle(setting, 'next', index, value, visit)
  }
  return tested({ kind: 'Unchanged', of, at: of.at }, setting, visit)
}

/** Goes back to the names in reach outside a formula once the formula has been read. */
const leaving = (setting: Setting, visit: Visit): Visit => (inner) => visit({ ...inner, scope: setting.scope, old: setting.old, near: setting.near, depth: setting.depth })

const everyChoice = (expr: Extract<Expr, { kind: 'Forall' }>, setting: Setting, target: Target, visit: Visit): Answer => {
  const inners: Array<Setting> = []
  const failed = eachChoice(expr.binds, setting, (inner): Fault | undefined => {
    inners.push(inner)
    return undefined
  })
  if (failed !== undefined) return failed
  const each = (from: number, so: Setting): Answer => {
    const inner = inners[from]
    return inner === undefined ? visit(so) : walk(expr.body, { ...so, scope: inner.scope }, target, (later) => each(from + 1, { ...later, scope: setting.scope }))
  }
  return each(0, setting)
}

/**
 * Reads a formula from left to right, as TLC does, and calls `visit` for each way it can hold. What a part gives a value
 * is known to every part after it.
 */
const walk = (expr: Expr, setting: Setting, target: Target, visit: Visit): Answer => {
  switch (expr.kind) {
    case 'Op': {
      if (expr.op === 'and') return inOrder(expr.args, 0, setting, target, visit)
      if (expr.op === 'or') {
        for (const part of expr.args) {
          const answer = walk(part, setting, target, visit)
          if (answer !== undefined) return answer
        }
        return undefined
      }
      const [left, right] = expr.args
      if (expr.op === 'implies' && left !== undefined && right !== undefined) {
        const held = holds(left, setting, 'the left side of =>')
        if (held.kind === 'Fault') return held
        return held.value ? walk(right, setting, target, visit) : visit(setting)
      }
      if (left === undefined || right === undefined || (expr.op !== 'eq' && expr.op !== 'in')) return tested(expr, setting, visit)
      const index = targetOf(left, setting, target)
      if (index === undefined || slotsOf(setting, target)[index] !== undefined) return tested(expr, setting, visit)
      if (expr.op === 'eq') {
        const value = evaluatePlain(right, setting)
        return value.kind === 'Fault' ? value : visit(assigned(setting, target, index, value))
      }
      const set = evaluate(right, setting)
      if (set.kind === 'Fault') return set
      const items = itemsOf(set)
      if (items.kind === 'Fault') return items
      for (const item of items.value) {
        const answer = visit(assigned(setting, target, index, item))
        if (answer !== undefined) return answer
      }
      return undefined
    }
    case 'Exists':
      return eachChoice(expr.binds, setting, (inner) => walk(expr.body, inner, target, leaving(setting, visit)))
    case 'Forall':
      return everyChoice(expr, setting, target, visit)
    case 'If': {
      const test = holds(expr.test, setting, 'the condition of an IF')
      return test.kind === 'Fault' ? test : walk(test.value ? expr.yes : expr.no, setting, target, visit)
    }
    case 'Case': {
      const arm = armOf(expr, setting)
      return arm.kind === 'Fault' ? arm : walk(arm.value, setting, target, visit)
    }
    case 'Let':
      return walk(expr.body, withDefinitions(setting, expr.definitions), target, leaving(setting, visit))
    case 'Name': {
      const meaning = meaningOf(expr.name, setting.scope)
      if (meaning?.kind === 'Passed' && expr.args.length === 0) return walk(meaning.expr, passedFrom(setting, meaning), target, leaving(setting, visit))
      const found = callableOf({ ...expr, args: [] }, setting)
      if (found === undefined || !('definition' in found)) return tested(expr, setting, visit)
      const inner = entering(setting, found, expr.args)
      return tooDeep(inner) ?? walk(found.definition.body, inner, target, leaving(setting, visit))
    }
    case 'Unchanged':
      return target === 'next' ? keep(expr.of, setting, visit) : tested(expr, setting, visit)
    case 'Square': {
      const answer = walk(expr.action, setting, target, visit)
      return answer ?? keep(expr.of, setting, visit)
    }
    case 'Number':
    case 'Text':
    case 'Truth':
    case 'Prime':
    case 'Apply':
    case 'Field':
    case 'Tuple':
    case 'Set':
    case 'Filter':
    case 'Image':
    case 'Function':
    case 'FunctionSet':
    case 'Record':
    case 'RecordSet':
    case 'Except':
    case 'Old':
    case 'Choose':
    case 'Lambda':
    case 'Symbol':
    case 'Always':
    case 'Fair':
    case 'Later':
      return tested(expr, setting, visit)
  }
}

const complete = (slots: Partial, model: Model): State | Fault => {
  const values = slots.flatMap((value) => value ?? [])
  if (values.length === model.variables.size) return values
  const missing = [...model.variables].filter(([, index]) => slots[index] === undefined).map(([name]) => name)
  return fault(`no value is given to ${missing.join(', ')}`)
}

const isFault = (found: State | Fault): found is Fault => 'kind' in found

const blank = (model: Model): Partial => Array.from({ length: model.variables.size }, () => undefined)

const settingAt = (model: Model, now: Partial, next: Partial | undefined): Setting => ({ model, scope: undefined, now, next, old: undefined, near: undefined, depth: 0 })

/** Calls `visit` with every state the model may start in, in TLC's order, until it answers false. The fault that ended the list, if one did. */
export const initialStates: {
  (init: Expr, visit: (state: State) => boolean): (model: Model) => Fault | undefined
  (model: Model, init: Expr, visit: (state: State) => boolean): Fault | undefined
} = dual(3, (model: Model, init: Expr, visit: (state: State) => boolean): Fault | undefined => {
  const failed = walk(init, settingAt(model, blank(model), undefined), 'now', (setting) => {
    const state = complete(setting.now, model)
    if (isFault(state)) return state
    return visit(state) ? undefined : ENOUGH
  })
  return failed === ENOUGH ? undefined : failed
})

/** What a visitor answers to end a list when nothing is wrong. */
const ENOUGH: Fault = fault('enough')

/** Every state one step after `state`, in TLC's order, then the fault that ended the list, if one did. */
export const successorsOf: {
  (next: Expr, state: State): (model: Model) => { readonly states: ReadonlyArray<State>; readonly fault: Fault | undefined }
  (model: Model, next: Expr, state: State): { readonly states: ReadonlyArray<State>; readonly fault: Fault | undefined }
} = dual(3, (model: Model, next: Expr, state: State): { readonly states: ReadonlyArray<State>; readonly fault: Fault | undefined } => {
  const states: Array<State> = []
  const failed = walk(next, settingAt(model, state, blank(model)), 'next', (setting) => {
    const found = complete(setting.next ?? [], model)
    if (isFault(found)) return found
    states.push(found)
    return undefined
  })
  return { states, fault: failed }
})

/** Whether a formula about one state holds in `state`. */
export const holdsIn: {
  (formula: Expr, state: State): (model: Model) => Result<boolean>
  (model: Model, formula: Expr, state: State): Result<boolean>
} = dual(3, (model: Model, formula: Expr, state: State): Result<boolean> => holds(formula, settingAt(model, state, undefined), 'an invariant'))

/** Whether a formula about a step holds from `state` to `next`. */
export const holdsAcross: {
  (formula: Expr, state: State, next: State): (model: Model) => Result<boolean>
  (model: Model, formula: Expr, state: State, next: State): Result<boolean>
} = dual(4, (model: Model, formula: Expr, state: State, next: State): Result<boolean> => holds(formula, settingAt(model, state, next), 'a property of a step'))
