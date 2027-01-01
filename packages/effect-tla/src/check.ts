import core from '@systemfsoftware/effect-tla-search-core'
import type { Claim as Range } from '@systemfsoftware/effect-tla-search-core'
import { Effect } from 'effect'
import { holdsAcross, holdsIn, initialStates, successorsOf } from './action.js'
import type { State } from './action.js'
import { wordsOfModules } from './builtins.js'
import { parseConfig, stringsIn } from './config.js'
import { EvaluationFailure, ReadFailure, RequestFailure, SearchFailure } from './errors.schema.js'
import { parseModule } from './parser.js'
import { planOf } from './resolve.js'
import type { Claim, Plan } from './resolve.js'
import type { CheckFailure } from './errors.schema.js'
import type { Place, Refusal } from './syntax.js'
import { fault as faultOf, keyOf, limit, show } from './value.js'
import type { Fault, Result } from './value.js'

/** A state as a module would write it: each variable with its value. */
export type StateText = Readonly<Record<string, string>>

export interface CheckRequest {
  /** The text of the TLA+ module. */
  readonly module: string
  /** The text of its configuration file. */
  readonly config: string
  /** The most states to keep. The check ends as `LimitReached` when the model has more. */
  readonly maxStates: number
  /** How many ranges of states are explored at once. The result is the same for every number. */
  readonly workers?: number
}

interface Explored {
  readonly count: number
  /** The state with this number, counted from 0 in the order it was found. */
  readonly stateAt: (index: number) => StateText | undefined
}

export type CheckResult =
  | ({ readonly kind: 'Passed' } & Explored)
  | ({ readonly kind: 'Violated'; readonly property: string; readonly trace: ReadonlyArray<StateText> } & Explored)
  | ({ readonly kind: 'Deadlocked'; readonly trace: ReadonlyArray<StateText> } & Explored)
  /** The model has more than this checker was told to hold, or can hold. Nothing was wrong in what it saw. */
  | ({ readonly kind: 'LimitReached'; readonly limit: string } & Explored)
  | { readonly kind: 'Unsupported'; readonly feature: string; readonly at: Place | undefined }

/** Why exploring stopped before every state was seen. */
type Stop =
  | { readonly kind: 'Broken'; readonly claim: string; readonly at: number | undefined; readonly after: State | undefined }
  | { readonly kind: 'Stuck'; readonly at: number }
  | { readonly kind: 'Wrong'; readonly fault: Fault; readonly at: number | undefined; readonly after: State | undefined }
  | { readonly kind: 'Full' }

const RANGE = 64

/** The states found so far. This is the one place that decides whether a state is new and gives it its number. */
const graphOf = (plan: Plan, maxStates: number) => {
  const states: Array<State> = []
  const parents: Array<number | undefined> = []
  const numbers = new Map<string, number>()
  const names = [...plan.model.variables.keys()]
  const { behavior } = plan

  const failing = (claims: ReadonlyArray<Claim>, holds: (claim: Claim) => Result<boolean>, at: number | undefined, after: State | undefined): Stop | undefined => {
    for (const claim of claims) {
      const held = holds(claim)
      if (held.kind === 'Fault') return { kind: 'Wrong', fault: held, at, after }
      if (!held.value) return { kind: 'Broken', claim: claim.name, at, after }
    }
    return undefined
  }

  /** Gives a state its number if it is new, and checks what must hold in it. */
  const add = (state: State, parent: number | undefined): Stop | undefined => {
    const key = state.map(keyOf).join('')
    if (numbers.has(key)) return undefined
    if (states.length >= maxStates) return { kind: 'Full' }
    const number = states.length
    numbers.set(key, number)
    states.push(state)
    parents.push(parent)
    return guarded(
      () => failing(plan.invariants, (claim) => holdsIn(plan.model, claim.formula, state), number, undefined),
      (fault) => ({ kind: 'Wrong', fault, at: number, after: undefined }),
    )
  }

  const textOf = (state: State): StateText =>
    Object.fromEntries(names.flatMap((name, index) => {
      const value = state[index]
      return value === undefined ? [] : [[name, show(value)]]
    }))

  const traceTo = (at: number | undefined, after: State | undefined): ReadonlyArray<StateText> => {
    const path: Array<State> = after === undefined ? [] : [after]
    let here = at
    while (here !== undefined) {
      const state = states[here]
      if (state !== undefined) path.unshift(state)
      here = parents[here]
    }
    return path.map(textOf)
  }

  const begin = (): Stop | undefined => {
    for (const claim of plan.required) {
      const held = holdsIn(plan.model, claim.formula, [])
      const fault = held.kind === 'Fault' ? held : held.value ? undefined : faultOf(`${claim.name} allows no behavior, because a part of it that reads no state is FALSE`)
      if (fault !== undefined) return { kind: 'Wrong', fault, at: undefined, after: undefined }
    }
    const assumed = failing(plan.assumptions, (claim) => holdsIn(plan.model, claim.formula, []), undefined, undefined)
    if (assumed !== undefined) return assumed
    const settled = failing(plan.settled, (claim) => holdsIn(plan.model, claim.formula, []), undefined, undefined)
    if (settled?.kind === 'Broken') return settled
    if (behavior === undefined) return undefined
    let stop: Stop | undefined
    // Each first state is checked as it is found, so a model with too many of them stops at the limit.
    const fault = initialStates(plan.model, behavior.init, (state) => {
      stop = add(state, undefined) ?? failing(plan.starts, (claim) => holdsIn(plan.model, claim.formula, state), undefined, state)
      return stop === undefined
    })
    return stop ?? (fault === undefined ? undefined : { kind: 'Wrong', fault, at: undefined, after: undefined })
  }

  /** What `read` gives, or a fault when the model nests deeper than JavaScript can follow. */
  const guarded = <A>(read: () => A, failed: (fault: Fault) => A): A => {
    try {
      return read()
    } catch (error: unknown) {
      if (error instanceof RangeError) return failed(limit('formulas nested deeper than JavaScript can follow'))
      throw error
    }
  }

  const explore = (range: Range) =>
    states.slice(range.first, range.first + range.size).map((state) => behavior === undefined ? { states: [], fault: undefined } : guarded(() => successorsOf(plan.model, behavior.next, state), (fault) => ({ states: [], fault })))

  /** Numbers what a range found, in order, and answers how many states were new. */
  const settle = (range: Range, found: ReturnType<typeof explore>): number | Stop => {
    const before = states.length
    for (const [index, after] of found.entries()) {
      const source = range.first + index
      const from = states[source]
      if (from === undefined) continue
      for (const state of after.states) {
        const stop = add(state, source) ?? failing(plan.steps, (claim) => holdsAcross(plan.model, claim.formula, from, state), source, state)
        if (stop !== undefined) return stop
      }
      if (after.fault !== undefined) return { kind: 'Wrong', fault: after.fault, at: source, after: undefined }
      if (after.states.length === 0 && plan.checkDeadlock) return { kind: 'Stuck', at: source }
    }
    return states.length - before
  }

  const explored = (): Explored => {
    const held = [...states]
    return {
      count: held.length,
      stateAt: (index) => {
        const state = held[index]
        return state === undefined ? undefined : textOf(state)
      },
    }
  }

  return { begin: () => guarded<Stop | undefined>(begin, (fault) => ({ kind: 'Wrong', fault, at: undefined, after: undefined })), explore, settle, traceTo, explored, count: () => states.length }
}

/** Hands out ranges until nothing is left. Ranges are explored side by side and numbered in order, so the number of workers changes nothing. */
const search = (plan: Plan, maxStates: number, workers: number) =>
  Effect.gen(function*() {
    const graph = graphOf(plan, maxStates)
    const ended = (stop: Stop): Effect.Effect<CheckResult, EvaluationFailure> => {
      switch (stop.kind) {
        case 'Broken':
          return Effect.succeed({ kind: 'Violated', property: stop.claim, trace: graph.traceTo(stop.at, stop.after), ...graph.explored() })
        case 'Stuck':
          return Effect.succeed({ kind: 'Deadlocked', trace: graph.traceTo(stop.at, undefined), ...graph.explored() })
        case 'Full':
          return Effect.succeed({ kind: 'LimitReached', limit: `${maxStates} states`, ...graph.explored() })
        case 'Wrong':
          if (stop.fault.limit === true) return Effect.succeed({ kind: 'LimitReached', limit: stop.fault.message, ...graph.explored() })
          return Effect.fail(EvaluationFailure.make({ reason: stop.fault.message, trace: graph.traceTo(stop.at, stop.after) }))
      }
    }
    const first = graph.begin()
    if (first !== undefined) return yield* ended(first)
    let state = core.start(graph.count())
    while (!core.finished(state)) {
      const ranges: Array<Range> = []
      for (let worker = 0; worker < workers; worker += 1) {
        const claimed = core.claim(state, RANGE)
        if (claimed.$ === 'Nothing') break
        state = claimed.search
        ranges.push(claimed.claim)
      }
      const found = yield* Effect.forEach(
        ranges,
        (range) => Effect.yieldNow.pipe(Effect.andThen(Effect.sync(() => ({ range, after: graph.explore(range) })))),
        { concurrency: workers },
      )
      for (const { range, after } of found) {
        const fresh = graph.settle(range, after)
        if (typeof fresh !== 'number') return yield* ended(fresh)
        const settled = core.settle(state, range, fresh)
        if (settled.$ === 'NotOpen') return yield* SearchFailure.make({ cause: 'the search took back a range it never handed out' })
        state = settled.search
      }
    }
    const passed: CheckResult = { kind: 'Passed', ...graph.explored() }
    return passed
  })

type Failed = Refusal & { readonly source: 'module' | 'configuration' }

const readAll = (request: CheckRequest): Plan | Failed => {
  const module = parseModule(request.module)
  if (module.kind === 'Refused') return { ...module.why, source: 'module' }
  const { extended, words: written } = module.value
  const words = new Set([...stringsIn(request.config), ...written.names, ...wordsOfModules(extended), ...written.strings])
  const order = new Map([...words].map((word, index) => [word, index]))
  const config = parseConfig({ source: request.config, order })
  if (config.kind === 'Refused') return { ...config.why, source: 'configuration' }
  const plan = planOf({ module: module.value, config: config.value, order })
  // What has a place is written in the module. What has none is a name the configuration asks for.
  return plan.kind === 'Read' ? plan.value : { ...plan.why, source: plan.why.at === undefined ? 'configuration' : 'module' }
}

const readDeep = (request: CheckRequest): Plan | Failed => {
  try {
    return readAll(request)
  } catch (error: unknown) {
    if (error instanceof RangeError) return { kind: 'Unsupported', feature: 'a module nested this deeply', at: undefined, source: 'module' }
    throw error
  }
}

const isCount = (value: number): boolean => Number.isSafeInteger(value) && value > 0

/** Checks a TLA+ model: explores every state it can reach, and looks for a broken property or a state with no way on. */
export const check = (request: CheckRequest): Effect.Effect<CheckResult, CheckFailure> =>
  Effect.suspend((): Effect.Effect<CheckResult, CheckFailure> => {
    const { maxStates, workers = 1 } = request
    if (!isCount(maxStates) || !isCount(workers)) return Effect.fail(RequestFailure.make({ reason: 'maxStates and workers must be whole numbers above 0' }))
    const plan = readDeep(request)
    if ('model' in plan) return search(plan, maxStates, workers)
    return plan.kind === 'Unsupported'
      ? Effect.succeed<CheckResult>({ kind: 'Unsupported', feature: plan.feature, at: plan.at })
      : Effect.fail(ReadFailure.make({ source: plan.source, reason: plan.message, ...plan.at }))
  }).pipe(Effect.catchDefect((cause) => Effect.fail(SearchFailure.make({ cause }))))
