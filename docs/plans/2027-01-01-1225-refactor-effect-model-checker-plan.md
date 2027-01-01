---
title: A TLA+ Checker We Own, Written in Effect - Plan
type: refactor
date: 2027-01-01
topic: effect-model-checker
artifact_contract: ce-unified-plan/v1
product_contract_source: ce-brainstorm
execution: code
---

# A TLA+ Checker We Own, Written in Effect - Plan

## Goal Capsule

- **Objective:** an engineer can check a TLA+ model from TypeScript, without Java, and trust the verdict and the package that gave it.
- **Means:** take over this fork, convert it to Effect part by part, and publish it under `@systemfsoftware`.
- **Product authority:** the maintainers of this repository.
- **Open blockers:** none for planning.

## Product Contract

### Summary

The fork becomes a systemfsoftware library. A new Effect package grows inside it, beside the old code, and takes over one part at a time. Each old part is deleted when its replacement lands. The official TLC checker decides what is correct. The old code is a reference to read: nothing new imports it, and it is never published.

### Problem Frame

The published npm package cannot be inspected. Its 255 built files are not in the repository. Its 527 source files do match the release commit `633b68c5`.

The source is too large to trust by reading. It holds about 400,000 lines, written in nine weeks, almost all of it by one author. Generated tables are part of that count.

| Part of `packages/tla-ts/src` | Lines | Thrown errors |
|---|---|---|
| TypeScript to TLA+ | 173,810 | 757 |
| Values, parser, evaluator, search and two fast paths | 118,858 | 1,123 |
| Third fast path (`step-engine`) | 34,284 | 282 |
| Proof runner (`prover`, `obligations`) | 29,728 | 256 |
| Language front end (`sany`) | 12,825 | 29 |
| TLC output and options (`tlc`) | 10,804 | 80 |
| Contracts, command line, PlusCal | 19,389 | 294 |

Four files build functions from text while running (`new Function`). Solvers run as child processes. Mutable values live at module level in 236 places.

The fork also holds something valuable: about 61,700 TLA+ files with the results recorded from the official checker. Those recordings came from the same author, so they need checking too.

A first check was made on 2027-01-01. The last official release, TLC 1.7.4, ran 307 cases picked at random, in a sealed box.

| Group | Cases | Same verdict and state count |
|---|---|---|
| checker | 100 | 82 |
| temporal | 100 | 86 |
| generated | 100 | 95 |
| imported | 7 | 7 |

Many of the 37 differences use features newer than 1.7.4, such as `ALIAS`, `POSTCONDITION` and `TLCGet("stats")`. Not all were explained. In one, `function_empty_domain_print`, the recording says a rule was broken and 1.7.4 says it was not.

### Key Decisions

- **KD1. The official checker is the judge.** We record its results ourselves, from TLC 1.7.4 with a pinned fingerprint and a pinned Java. Upstream's recordings are only a list of cases. They name an unreleased TLC build, so a case that needs a newer feature is left out until we pin a newer release. Governs R1, R2.
- **KD2. A new package beside the old code, in the same repository.** An Effect shell around the old code would leave everything we cannot trust in place. Changing the old files one by one would carry their shared state and broken rules into every change. A package in the main systemfsoftware repository was the alternative. Keeping the fork keeps the cases and their history beside the code that replaces the rest. Governs R3, R4, R13.
- **KD3. TLA+ models come first, the TypeScript translator last.** A TLA+ file goes in; a verdict and a trace come out. The translator is the largest part and the riskiest: a wrong translation can pass a broken design. It stays in the tree, unbuilt and unpublished, until its turn. Governs R5, R6.
- **KD4. One way to evaluate.** The three fast paths exist for speed and hold the code built from text. None of them is carried over. Speed returns only as one measured path that gives the same results. Governs R7, R8.
- **KD5. Upstream is read, not merged.** It lands hundreds of commits a week. Once parts are replaced, merging has no meaning. We read its fixes for the parts we keep and add the missing cases. Governs R9.
- **KD6. Nothing here runs outside a sealed box until we have replaced or reviewed it.** Governs R10, R11.
- **KD7. Bend proves the search; Effect does the rest.** Each new state gets the next number, so the states still to explore are always one range of numbers. Bend hands out parts of that range, takes back results and says when the search is finished. Its laws say that no number is handed out twice or left out, and that it never finishes early. The parser, values, evaluator, numbering, traces, workers and errors are TypeScript with Effect. The proof does not reach that side: it cannot see a dropped state, a wrong comparison or a wrong count of new states. So one place numbers the states for all workers, and the full state sets are compared with the official checker (R1). A worker that fails before giving its range back ends the whole check as a typed failure. Governs R1, R3, R4.

### Requirements

**Correct results**
- R1. A frozen list names every supported case: all hand-written ones, and generated ones left after equal cases are dropped by a fixed rule. For each, our verdict, full set of distinct states and shortest-trace length equal those of our pinned official checker. A case leaves the list only in a reviewed change that says why.
- R2. A model or configuration file that uses something we do not support fails with a named error. It never passes. That includes the configuration entries `SYMMETRY`, `VIEW`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `ALIAS` and `POSTCONDITION`.
- R14. A check ends with one of five results: passed, violated, deadlocked, unsupported, or over its state or memory limit. Passed means every reachable state was explored without an error. An error in the model itself, such as `CHOOSE` with no witness or comparing a number with a string, is a typed evaluation error with the trace that led to it. An unexpected error is a typed failure. Neither ever passes. A violation already found is reported even if a limit is reached later.
- R15. A violation returns its trace as typed data. In our tests, the official checker accepts that trace as a behavior of the model that ends in the same violation.
- R3. No state that the official checker reaches is skipped, and none is counted twice, with one worker or several. States are told apart by their whole value, never by a fingerprint alone.

**Effect library**
- R4. Checking is an Effect program. Failures are typed errors, files and workers are services, and stopping it stops all its work.
- R5. The first release accepts TLA+ modules and their configuration files, and checks invariants, deadlock, and safety properties over states and steps. A liveness property (`<>`, `[]<>`, `WF_`, `SF_`, `~>`) is refused with a named error.
- R6. TypeScript input is refused by the first release, with a named error.
- R7. No code is built from text at run time. Lint refuses `eval`, `new Function` and `node:vm` in published source.
- R8. A faster path ships only when its gain is larger than the difference between two runs of the plain path, and its verdict, state set and trace length match the plain path on every listed case.

**Maintained by us**
- R9. Each change of ours that follows an upstream fix names that upstream commit.
- R10. The install runs no scripts, and the package has no runtime dependency outside `effect` and the `@systemfsoftware` family. The compiled Bend code ships inside it and needs nothing else.
- R11. Each release is built by our own pipeline from a commit in this repository with pinned tools, and anyone can rebuild the same files from it.
- R12. Checks, lint rules, release and repository layout come from the systemfsoftware family, unchanged.
- R13. Each replaced part deletes the old one in the same change, and no new file imports an old one. The website, study data and upstream release jobs are deleted first. The TLA+ case files stay until our own list replaces them.

### Acceptance Examples

- AE1. **Covers R1.** Given a two-step release model where the old copy may stop first, when it is checked, then the verdict is a violation and the trace has the official checker's length.
- AE2. **Covers R2, R6.** Given a module that uses an unsupported operator, or a `.ts` file, when it is checked, then the run fails and names the operator or the file type.
- AE3. **Covers R3.** Given one model checked with one worker and with four, then both report the same distinct state count as the official checker.
- AE4. **Covers R4.** Given a check in progress, when the caller interrupts it, then every worker ends and no file is left behind.
- AE5. **Covers R11.** Given a published version, when its commit is rebuilt, then every file is byte for byte the same.

### Success Criteria

- Every supported case agrees with the official checker, and the supported share of the case list is printed by the same run.
- No old source file remains in the published package.
- The checker checks at least one of our own protocol models in place of the Java tool.

### Scope Boundaries

**Later, each with its own decision**
- Liveness properties. They come next, because a stuck protocol is one of the faults we want to find.
- The TypeScript to TLA+ translator, including React support.
- The proof runner and its solvers.
- PlusCal.

**Outside this work**
- The website, blog, npm studies and agent skills.
- Keeping the upstream command line or API compatible.

### Dependencies / Assumptions

- The official checker needs Java. It runs only where we record results, never in the published package.
- Most of the 61,700 cases are generated. How many test something different is not known.
- Nothing in the fork has been built or run by us.

### First Slice

One of our own protocol models and a fixed sample of 40 cases, drawn from every group and not picked by hand, checked with one worker and with four. It reads booleans, integers, sets, records, functions, `EXCEPT`, `CHOOSE`, quantifiers, `Init`, `Next`, invariants, step properties and deadlock. A sampled case outside that range must end as unsupported, and the run prints how many did.

Stop and change the design if any of these happens:
- a model the official checker rejects passes ours, and the cause is not a named fault with its own case;
- the Bend search cannot be proved, needs code we do not own, or its TypeScript does not compile;
- the slice needs code from the old package.

### Outstanding Questions

**Deferred to planning**
- When does the repository leave GitHub's fork network? Until then, local clones send pull requests to our fork by default.
- Of the 37 sampled recordings that differ, which use a newer feature and which are wrong?

### Sources / Research

- `AGENTS.md`: upstream's rule to match the official checker and never copy its bugs.
- `packages/conformance/scripts/record.ts` and `packages/conformance/scripts/fetch-tlc.ts`: how results are recorded.
- `packages/tla-ts/src/codegen.ts`, `packages/tla-ts/src/typed-tier-runtime.ts`, `packages/tla-ts/src/graph-codec.ts`, `packages/tla-ts/src/js-tla-evaluator.ts`: the code built from text.
- `systemfsoftware/api-extractor-effect`: an earlier port that keeps byte-identical output with the original tool.

## Planning Contract

This contract covers the First Slice only. It lands as one pull request.

### Key Technical Decisions

- KTD1. **The old packages stay where they are and leave the workspace.** Nothing installs, builds, lints or imports them. The TLA+ case files under `packages/conformance/test` are read only as data. Moving 61,700 files would make a change that nobody can review. Governs R10, R13.
- KTD2. **A value has one form for each meaning.** Tuples, sequences, records and functions are all a function with a sorted domain. Sets are sorted and hold each item once. So equality follows TLA+ and not the way a value was written. Governs R1.
- KTD3. **Comparing values of different kinds is an evaluation error,** as in TLC. A model value equals only itself. Governs R1, R14.
- KTD4. **A state's key is the full text of its values.** Each kind is written so that no two different values give the same text. One table maps keys to numbers. Governs R3.
- KTD5. **Next-state formulas are walked in order, with what is assigned so far passed on.** `x' = e` and `x' \in S` assign when `x'` has no value and test when it has one. Conjunction, disjunction, `\E`, `IF`, `CASE`, `LET` and operator calls all pass it on. Each successor is checked as soon as it is found, which is TLC's order. Governs R1.
- KTD6. **Names are resolved before anything runs.** An unknown name, a wrong number of arguments or a name defined twice fails as a syntax error, even where the model would never reach it. Governs R2.
- KTD7. **Refusal is the default.** The parser, the resolver and the configuration reader each list what they accept. Everything else is unsupported and is named. Governs R2, R5.
- KTD8. **Evaluation is plain synchronous code that returns a value or a fault.** Effect starts at the check itself: it runs each handed-out range in a fiber, yields between ranges, and turns faults into typed errors. Governs R4.
- KTD9. **Workers are fibers in this slice.** The Bend core hands each one its range, and one place numbers the states. Operating-system threads need a measured gain first. Governs R3, R8.

### Order

U1, then U2 and U3, then U4, then U5. U6 runs beside them, because TLC's answers do not depend on our code.

### Risks

- TLC is undocumented in places. Where a case shows a rule we did not expect, the case decides and a comment names it.
- The sample may hold many cases outside the slice. The run prints how many ended as unsupported. More than half means the slice grows before it lands.

## Implementation Units

### U1. Our own workspace and the proved search core
- **Goal:** the repository builds with our tools, and the search core is proved and compiled.
- **Requirements:** R3, R10, R12, R13.
- **Files:** `package.json`, `pnpm-workspace.yaml`, `turbo.json`, `packages/effect-tla-search-core/`.
- **Approach:** KTD1. The laws are frozen by fingerprint, and a build refuses changed laws.
- **Test scenarios:** the proof run is the test. No TypeScript test repeats a law.
- **Verification:** `pnpm proof` prints `ALL PROOFS CHECK`; `pnpm build` writes the core.

### U2. Reader: modules and configuration files
- **Goal:** text becomes a resolved module and a resolved configuration, or a named error.
- **Requirements:** R2, R5, R6.
- **Files:** `packages/effect-tla/src/syntax.ts`, `lexer.ts`, `parser.ts`, `resolve.ts`, `config.ts`, `errors.schema.ts`.
- **Approach:** KTD6, KTD7. Conjunction and disjunction lists follow their column. Operator precedence follows the TLA+ tables, and two operators that may not meet without brackets are refused.
- **Test scenarios:** through the published check only: a list nested in a list by column; an unsupported operator; an unsupported configuration entry; an unknown name in a definition that is never used; a `.ts` file.
- **Verification:** the syntax and configuration cases of U6 agree.

### U3. Values and evaluation
- **Goal:** an expression gives TLC's value or TLC's refusal.
- **Requirements:** R1, R14.
- **Files:** `packages/effect-tla/src/value.ts`, `evaluate.ts`, `builtins.ts`.
- **Approach:** KTD2, KTD3, KTD8.
- **Test scenarios:** the false-pass list in U6, each judged by TLC.
- **Verification:** those cases agree.

### U4. Steps and states
- **Goal:** initial states and successors are found in TLC's order and numbered once.
- **Requirements:** R1, R3, R15.
- **Files:** `packages/effect-tla/src/action.ts`, `states.ts`.
- **Approach:** KTD4, KTD5.
- **Test scenarios:** a variable left without a value; an assignment inside `IF`, `CASE`, `LET` and `\E`; `x'` read before it has a value.
- **Verification:** the state sets equal TLC's dumps.

### U5. The check
- **Goal:** `check` is an Effect program with the five results and typed errors.
- **Requirements:** R3, R4, R14, R15.
- **Files:** `packages/effect-tla/src/check.ts`, `mod.ts`.
- **Approach:** KTD8, KTD9. Limits on states come from the caller and have no hidden default.
- **Test scenarios:** the same result with one worker and four; a check interrupted half way; a limit reached; a violation found before the limit.
- **Verification:** `pnpm test`.

### U6. TLC's answers
- **Goal:** every case carries an answer we recorded ourselves.
- **Requirements:** R1, R15.
- **Files:** `packages/effect-tla/cases/`, `scripts/record.ts`, `scripts/pick-cases.ts`.
- **Approach:** the script runs pinned TLC 1.7.4 with no network and stores the verdict, the states and the trace length. It picks the 40 sampled cases by a fixed rule, so nobody chooses them. The false-pass list and our handover model are added by name. Each trace we report is turned into a model that TLC must accept.
- **Test scenarios:** the cases are the scenarios.
- **Verification:** recording twice gives the same files.

## Verification Contract

| Gate | Command | Passes when |
|---|---|---|
| Laws | `pnpm proof` | `ALL PROOFS CHECK` |
| Types | `pnpm typecheck` | no error |
| Lint | `pnpm lint` | no error |
| Cases | `pnpm test` | every case agrees with TLC, with one worker and four |
| Build | `pnpm build` | `dist` holds the package, and no file comes from the old packages |

## Definition of Done

- All gates pass from a clean checkout.
- No case that TLC rejects ends as passed.
- The run prints how many cases agreed and how many were unsupported.
- None of the First Slice's three stop conditions happened.
- Half-finished attempts are removed from the diff.
