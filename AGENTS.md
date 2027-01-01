# effect-tla

A TLA+ model checker in Effect. `packages/effect-tla` reads, evaluates and searches. `packages/effect-tla-search-core` is the proved search, written in Bend.

## Rules

- `packages/tla-ts` and `packages/conformance` are the old code. Read them; never import, build or run them. A change that replaces a part of them deletes that part.
- TLC 1.7.4 decides what is correct. When our answer differs from a recorded one, fix the checker. Never edit a `tlc.json` by hand: `bun scripts/record.ts` writes them.
- Refuse what is not understood, by name. A model that passes here and not in TLC is the worst fault this package can have; add it to `packages/effect-tla/cases/traps`.
- After a change to how models are read or evaluated, write new models that attack it and ask TLC about them. 2,300 recorded models showed no false pass where 250 written for the purpose found five causes.
- `LAWS.bend` is frozen by its fingerprint in `FREEZE.json`. A change to a law changes what the checker promises, so it is a change of its own.
- No runtime dependency outside `effect` and `@systemfsoftware`. No code is built from text at run time.
- A change that follows an upstream fix names that upstream commit.

## Checks

`pnpm typecheck`, `pnpm lint`, `pnpm test`, `pnpm build`, and `pnpm proof` for the search core.
