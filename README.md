# effect-tla

Check a [TLA+](https://github.com/tlaplus/tlaplus) model from TypeScript, as an [Effect](https://effect.website) program, without Java.

> [!NOTE]
> Nothing is published yet. This repository is a fork of [`tla-ts`](https://github.com/aidenybai/tla-ts) that is being replaced part by part. `packages/tla-ts` and `packages/conformance` are the old code. It is kept to read, and nothing here builds or imports it.

```ts
import { check } from '@systemfsoftware/effect-tla'
import { Effect } from 'effect'

const program = Effect.gen(function*() {
  const result = yield* check({
    module: `
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Small == x < 3
====`,
    config: 'INIT Init\nNEXT Next\nINVARIANT Small',
    maxStates: 100_000,
  })
  return result.kind === 'Violated' ? result.trace : result.kind
})
// [{ x: '0' }, { x: '1' }, { x: '2' }, { x: '3' }]
```

## What it answers

| Result | Meaning |
|---|---|
| `Passed` | Every state the model can reach was explored, and nothing was wrong. |
| `Violated` | A property is broken. The trace leads there by the fewest steps. |
| `Deadlocked` | A state has no next step. The trace leads to it. |
| `LimitReached` | The model has more than `maxStates` states, or is larger than the checker can hold. `limit` says which. |
| `Unsupported` | The model uses something this checker does not evaluate. `feature` names it. |

A module or configuration that is not valid fails with `ReadFailure`. A formula that has no value, such as `1 = "1"`, fails with `EvaluationFailure` and the trace to it. None of these ever counts as passed.

Interrupting a check stops it after the range of 64 states it is exploring.

## What it reads

Modules that extend `Naturals`, `Integers`, `Sequences`, `FiniteSets` and `TLC`, with a TLC configuration file. It checks invariants, deadlock, and properties of one state or one step.

It refuses, by name: liveness (`<>`, `~>`, and fairness in a property), `ENABLED`, modules inside modules, named instances, and the configuration entries `SYMMETRY`, `VIEW`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `ALIAS` and `POSTCONDITION`. Fairness in a specification is read and not needed, because it removes no state.

## Why to trust it

- **The official checker is the judge.** Each case in [`packages/effect-tla/cases`](packages/effect-tla/cases) carries the verdict, the states and the trace that TLC 1.7.4 gave. The tests compare all three, with one worker and with four.
- **The search is proved.** [`packages/effect-tla-search-core`](packages/effect-tla-search-core) hands out the states to explore. Its laws, checked by [Bend](https://github.com/HigherOrderCO/Bend), say that no state is handed out twice or left out, and that the search never ends early.
- **States are compared by their whole value,** never by a fingerprint.

`CHOOSE` takes the first value that fits, as TLC does. Strings and field names come in the order TLC meets them: the configuration, the names in the module, the standard modules, then the strings in the module. TLA+ leaves the choice open, so a model should not depend on it.

One difference is known: a model that recurses a thousand levels deep can pass here where TLC runs out of stack.

## Work on it

```bash
pnpm install --ignore-scripts && pnpm run prepare
pnpm typecheck && pnpm lint && pnpm test && pnpm build
pnpm proof    # needs Bend 2
```

`bun scripts/record.ts`, run in `packages/effect-tla`, asks TLC again. The top of that file says what it needs.

## License

MIT, as the original. See [LICENSE](LICENSE).
