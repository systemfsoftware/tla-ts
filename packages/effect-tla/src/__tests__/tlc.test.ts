/// <reference types="vite/client" />
import { describe, it } from '@systemfsoftware/vitest'
import { Effect, Exit, Fiber } from 'effect'
import { check } from '../mod.js'
import type { CheckRequest } from '../mod.js'
import { stateLine } from './tlc-text.js'

/** What TLC answered, as scripts/record.ts wrote it. */
interface Recorded {
  readonly verdict: string
  readonly trace: ReadonlyArray<string>
  readonly states: ReadonlyArray<string>
}

const modules = import.meta.glob<string>('../../cases/*/*/*.tla', { query: '?raw', import: 'default', eager: true })
const configs = import.meta.glob<string>('../../cases/*/*/*.cfg', { query: '?raw', import: 'default', eager: true })
const answers = import.meta.glob<Recorded>('../../cases/*/*/tlc.json', { import: 'default', eager: true })

/** The cases this checker refuses, each with what it names. A case moves in or out only on purpose. */
const UNSUPPORTED: ReadonlyMap<string, string> = new Map([
  ['Lasso', 'the temporal operator <>'],
  ['CanStep', 'ENABLED'],
  ['generated-live_many_starts__strong__infinitely_often', 'the temporal operator <>'],
  ['imported-test23', 'a definition of an operator symbol'],
  ['modules-inner_sees_outer_constant', 'a module inside a module'],
  ['standard-json_trace_no_violation', 'the configuration entry POSTCONDITION'],
  ['syntax-selection_with_arguments_names_action_lambda', 'a name from an instance'],
  ['errors-box_in_action_constraint', 'the configuration entry ACTION_CONSTRAINT'],
  ['generated-live_choice__weak__equivalence', 'the temporal operator <>'],
  ['imported-EmptySetEqStates', 'ASSUME inside a theorem'],
  ['modules-state_function_read_violated', 'a module inside a module'],
  ['temporal-recursive_fairness_state_guard_overflows', 'a specification that is not Init /\\ [][Next]_vars with fairness'],
  ['errors-two_boxes', 'a specification that is not Init /\\ [][Next]_vars with fairness'],
  ['modules-parameterized_process_index', 'a module inside a module'],
  ['standard-stats_invariant', 'the operator TLCGet'],
  ['temporal-forall_non_constant_set_temporal_body', 'the temporal operator <>'],
  ['config-possible', 'the configuration entry _POSSIBLE'],
  ['errors-sf_through_constant_operator', 'C replaced by a formula that reads a variable'],
  ['generated-space_exists__let__state_constraint', 'the configuration entry CONSTRAINT'],
])

const models = Object.entries(modules).map(([path, module]) => {
  const folder = path.slice(0, path.lastIndexOf('/'))
  const name = folder.slice(folder.lastIndexOf('/') + 1)
  const config = configs[path.replace(/\.tla$/, '.cfg')] ?? ''
  const unsupported = UNSUPPORTED.get(name)
  const { verdict = 'not recorded', trace = [], states = [] } = answers[`${folder}/tlc.json`] ?? {}
  const expected = unsupported === undefined ? { verdict, trace, states } : { unsupported }
  return { name, expected, request: { module, config, maxStates: 10_000 } }
})

/** What we found, in the words of a recorded answer. TLC stops with an error where we fail with one. */
const answerTo = (request: CheckRequest) =>
  check(request).pipe(
    Effect.map((result) => {
      if (result.kind === 'Unsupported') return { unsupported: result.feature }
      const states = Array.from({ length: result.count }, (_, index) => stateLine(result.stateAt(index) ?? {}))
      return { verdict: result.kind, trace: 'trace' in result ? result.trace.map(stateLine) : [], states: states.sort() }
    }),
    // TLC stops with an error for a model it cannot read and for one that has no value.
    Effect.catchTags({
      ReadFailure: () => Effect.succeed({ verdict: 'Refused', trace: [], states: [] }),
      EvaluationFailure: () => Effect.succeed({ verdict: 'Refused', trace: [], states: [] }),
    }),
  )

describe(`${models.length - UNSUPPORTED.size} models answered as TLC answers, ${UNSUPPORTED.size} refused by name`, () => {
  for (const { name, expected, request } of models) {
    it(name, function*({ expect }) {
      const one = yield* answerTo({ ...request, workers: 1 })
      const four = yield* answerTo({ ...request, workers: 4 })
      yield* expect({ one, four }).toEqual({ one: expected, four: expected })
    })
  }
})

const counting = (config: string, maxStates: number): CheckRequest => ({
  module: '---- MODULE Count ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x\' = x + 1\nSmall == x < 3\n====',
  config: `INIT Init\nNEXT Next\n${config}`,
  maxStates,
})

describe('a model with no end', () => {
  it('Should_SayTheLimitWasReached_When_TheModelHasMoreStates', function*({ expect }) {
    const result = yield* check(counting('', 100))
    yield* expect(result).toMatchObject({ kind: 'LimitReached', limit: '100 states', count: 100 })
  })

  it('Should_ReportABrokenInvariant_When_ItIsFoundBeforeTheLimit', function*({ expect }) {
    const result = yield* check(counting('INVARIANT Small', 100))
    yield* expect(result).toMatchObject({ kind: 'Violated', property: 'Small', trace: [{ x: '0' }, { x: '1' }, { x: '2' }, { x: '3' }] })
  })

  it('Should_End_When_ItIsInterrupted', function*({ expect }) {
    const search = yield* Effect.forkChild(check({ ...counting('', 2 ** 30), workers: 4 }))
    yield* Effect.yieldNow
    yield* Fiber.interrupt(search)
    const exit = yield* Fiber.await(search)
    yield* expect(exit).toSatisfy(Exit.hasInterrupts, 'the search ended by interruption')
  })
})

describe('what it cannot use', () => {
  it('Should_Fail_When_TheLimitIsNotACount', function*({ expect }) {
    const failure = yield* Effect.flip(check(counting('', Number.NaN)))
    yield* expect(failure).toMatchObject({ _tag: 'RequestFailure' })
  })

  it('Should_NameTheEntry_When_TheConfigurationAsksForMore', function*({ expect }) {
    const result = yield* check(counting('CONSTRAINT Small', 100))
    yield* expect(result).toMatchObject({ kind: 'Unsupported', feature: 'the configuration entry CONSTRAINT' })
  })

  it('Should_Fail_When_ItIsGivenTypeScript', function*({ expect }) {
    const failure = yield* Effect.flip(check({ module: 'export const x = 1', config: '', maxStates: 1 }))
    yield* expect(failure).toMatchObject({ _tag: 'ReadFailure', message: expect.stringContaining('not a TLA+ module') })
  })
})
