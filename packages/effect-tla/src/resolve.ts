import { IMPORTED, MODULES } from './builtins.js'
import type { Config } from './config.js'
import type { Model } from './evaluate.js'
import { childrenOf } from './syntax.js'
import type { Bind, Definition, Expr, Level, Module, Param, Place, Read, Refusal } from './syntax.js'
import type { Fault, Order, Value } from './value.js'

/** A model with its names resolved, and what to check about it. */
export interface Plan {
  readonly model: Model
  /** Nothing when the model has no states, only assumptions. */
  readonly behavior: { readonly init: Expr; readonly next: Expr } | undefined
  /** Parts of the specification that read no state. When one is false, the specification allows nothing and is an error. */
  readonly required: ReadonlyArray<Claim>
  readonly assumptions: ReadonlyArray<Claim>
  /** Invariants that read no state. One that is false is broken even if the model has no state to break it in. */
  readonly settled: ReadonlyArray<Claim>
  readonly invariants: ReadonlyArray<Claim>
  /** Formulas that must hold in every first state. */
  readonly starts: ReadonlyArray<Claim>
  /** Formulas that must hold for every step. */
  readonly steps: ReadonlyArray<Claim>
  readonly checkDeadlock: boolean
}

export interface Claim {
  readonly name: string
  readonly formula: Expr
}

const TOP: Place = { line: 1, column: 1 }

// Names the standard modules define and this checker does not know yet. They are refused by name where a check needs them.
const UNREAD: ReadonlyMap<string, ReadonlyArray<readonly [string, number]>> = new Map([
  ['TLC', [['JavaTime', 0], ['TLCGet', 1], ['TLCSet', 2], ['RandomElement', 1], ['Any', 0], ['ToString', 1]]],
])

const LATER: ReadonlySet<string> = new Set([...UNREAD.values()].flatMap((names) => names.map(([name]) => name)))

/** What a name takes, and what it is about. */
interface Entry {
  readonly params: ReadonlyArray<number>
  readonly level: Level
  /** Whether it was only announced, so that its definition is still to come. */
  readonly announced: boolean
}
type Names = ReadonlyMap<string, Entry>

const entry = (params: ReadonlyArray<number>, level: Level, announced = false): Entry => ({ params, level, announced })

const highest = (levels: ReadonlyArray<Level>): Level => levels.reduce<Level>((a, b) => a > b ? a : b, 0)

const LOGIC: ReadonlySet<string> = new Set(['and', 'or', 'not', 'implies', 'iff'])

/** Checks that every name is defined once, before its use, and is used as TLA+ allows. */
const resolverOf = ({ module, config }: { readonly module: Module; readonly config: Config }) => {
  let refusal: Refusal | undefined = undefined
  /** What each announced name is about, as far as its definition has been read. Read again until nothing changes. */
  const learned = new Map<string, Level>()
  const symbols = new Set(module.extended.flatMap((name) => MODULES.get(name)?.symbols ?? []))

  function syntax(message: string, at: Place | undefined): void {
    refusal ??= { kind: 'Syntax', message, at }
  }

  function declared(names: Names, name: string, found: Entry, at: Place): Names {
    const before = names.get(name)
    if (before?.announced === true && before.params.length !== found.params.length) syntax(`${name} is announced with another number of parameters`, at)
    if (before?.announced === false) syntax(`${name} is already defined`, at)
    if (before?.announced === true && found.level > before.level) {
      learned.set(name, found.level)
    }
    return new Map([...names, [name, found]])
  }

  function bound(names: Names, binds: ReadonlyArray<Bind>, at: Place, inExcept: boolean): { readonly inner: Names; readonly level: Level } {
    let inner = names
    const levels: Array<Level> = []
    for (const bind of binds) {
      levels.push(visit(bind.set, names, inExcept))
      for (const name of bind.names) inner = declared(inner, name, entry([], 0), at)
    }
    return { inner, level: highest(levels) }
  }

  function announced(names: Names, params: ReadonlyArray<Param>, at: Place): Names {
    let inner = names
    for (const { name, count } of params) inner = declared(inner, name, entry(Array.from({ length: count }, () => 0), learned.get(name) ?? 0, true), at)
    return inner
  }

  function bodyLevel(names: Names, definition: Definition, inExcept = false): Level {
    let inner = names
    for (const param of definition.params) inner = declared(inner, param.name, entry(Array.from({ length: param.count }, () => 0), 0), definition.at)
    if (definition.self) inner = new Map([...inner, [definition.name, entry([], 0)]])
    return visit(definition.body, inner, inExcept)
  }

  function defined(names: Names, definition: Definition, inExcept = false): Names {
    return declared(names, definition.name, entry(definition.params.map((param) => param.count), bodyLevel(names, definition, inExcept)), definition.at)
  }

  /** An argument, which is an operator where the parameter stands for one. */
  function argument(expr: Expr, count: number, names: Names, inExcept: boolean): Level {
    if (count === 0) return visit(expr, names, inExcept)
    if (expr.kind === 'Lambda') {
      if (expr.definition.params.length !== count) syntax(`this operator needs ${count} parameters`, expr.at)
      return bodyLevel(names, expr.definition, inExcept)
    }
    if (expr.kind === 'Symbol') {
      if (count !== 2 || (IMPORTED.has(expr.op) && !symbols.has(expr.op))) syntax(`the operator ${expr.op} does not fit here`, expr.at)
      return 0
    }
    const found = expr.kind === 'Name' && expr.args.length === 0 ? names.get(expr.name) : undefined
    if (found?.params.length !== count) syntax(`an operator with ${count} parameters is needed here`, expr.at)
    return found?.level ?? 0
  }

  function all(exprs: ReadonlyArray<Expr>, names: Names, inExcept: boolean): Level {
    return highest(exprs.map((expr) => visit(expr, names, inExcept)))
  }

  /** Checks an expression and answers what it is about. */
  function visit(expr: Expr, names: Names, inExcept = false): Level {
    switch (expr.kind) {
      case 'Number':
        if (expr.value > 2147483647) refusal ??= { kind: 'Unsupported', feature: `the number ${expr.value}`, at: expr.at }
        return 0
      case 'Text':
      case 'Truth':
        return 0
      case 'Name': {
        const found = names.get(expr.name)
        if (found === undefined) syntax(`${expr.name} is not defined`, expr.at)
        else if (found.params.length !== expr.args.length) {
          syntax(`${expr.name} takes ${found.params.length} arguments, and has ${expr.args.length}`, expr.at)
        }
        return highest([found?.level ?? 0, ...expr.args.map((arg, index) => argument(arg, found?.params[index] ?? 0, names, inExcept))])
      }
      case 'Op': {
        if (IMPORTED.has(expr.op) && !symbols.has(expr.op)) syntax(`the operator ${expr.op} needs a standard module`, expr.at)
        const level = all(expr.args, names, inExcept)
        if (level === 3 && !LOGIC.has(expr.op)) syntax(`the operator ${expr.op} takes no formula about a whole behavior`, expr.at)
        return level
      }
      case 'Prime':
      case 'Unchanged':
        if (visit(expr.of, names, inExcept) > 1) syntax('an expression that reads the next state cannot be primed', expr.at)
        return 2
      case 'Always':
        if (visit(expr.of, names, inExcept) === 2 && expr.of.kind !== 'Square') refusal ??= { kind: 'Unsupported', feature: '[] before a step that is not [A]_v', at: expr.at }
        return 3
      case 'Square':
        if (visit(expr.action, names, inExcept) > 2) syntax('[A]_v needs a step', expr.at)
        if (visit(expr.of, names, inExcept) > 1) syntax('the part after "]_" cannot read the next state', expr.at)
        return 2
      case 'Fair':
        all(expr.parts, names, inExcept)
        return 3
      case 'Later':
        all(expr.parts, names, inExcept)
        return expr.level
      case 'Filter': {
        const { inner, level } = bound(names, [expr.bind], expr.at, inExcept)
        return highest([level, visit(expr.keep, inner, inExcept)])
      }
      case 'Choose': {
        const { inner, level } = bound(names, [expr.bind], expr.at, inExcept)
        return highest([level, visit(expr.body, inner, inExcept)])
      }
      case 'Image':
      case 'Function': {
        const { inner, level } = bound(names, expr.binds, expr.at, inExcept)
        return highest([level, visit(expr.value, inner, inExcept)])
      }
      case 'Exists':
      case 'Forall': {
        const { inner, level } = bound(names, expr.binds, expr.at, inExcept)
        return highest([level, visit(expr.body, inner, inExcept)])
      }
      case 'Record':
      case 'RecordSet':
        if (new Set(expr.fields.map(([field]) => field)).size < expr.fields.length) syntax('a field is given twice', expr.at)
        return all(childrenOf(expr), names, inExcept)
      case 'Except': {
        const levels = [visit(expr.of, names, inExcept)]
        for (const update of expr.updates) {
          for (const step of update.path) if (step.kind === 'Index') levels.push(visit(step.index, names, inExcept))
          levels.push(visit(update.value, names, true))
        }
        return highest(levels)
      }
      case 'Old':
        if (!inExcept) syntax('@ has a meaning only inside EXCEPT', expr.at)
        return 0
      case 'Let': {
        let inner = announced(names, expr.recursive, expr.at)
        for (const definition of expr.definitions) inner = defined(inner, definition, inExcept)
        complete(inner, expr.recursive, expr.at)
        return visit(expr.body, inner, inExcept)
      }
      case 'Lambda':
      case 'Symbol':
        syntax('an operator stands where a value is needed', expr.at)
        return 0
      case 'Apply':
      case 'Field':
      case 'Tuple':
      case 'Set':
      case 'FunctionSet':
      case 'If':
      case 'Case':
        return all(childrenOf(expr), names, inExcept)
    }
  }

  function complete(names: Names, recursive: ReadonlyArray<Param>, at: Place): void {
    for (const { name } of recursive) if (names.get(name)?.announced === true) syntax(`${name} is announced and never defined`, at)
  }

  function standardNames(): Names {
    let found: Names = new Map([['STRING', entry([], 0)]])
    for (const name of module.extended) {
      const standard = MODULES.get(name)
      if (standard === undefined) refusal ??= { kind: 'Unsupported', feature: `the module ${name}`, at: undefined }
      const later = (UNREAD.get(name) ?? []).map(([unread, count]): readonly [string, Entry] => [unread, entry(Array.from({ length: count }, () => 0), 0)])
      found = new Map([...found, ...[...standard?.names ?? []].map(([defines, params]): readonly [string, Entry] => [defines, entry(params, 0)]), ...later])
    }
    return found
  }

  function globalNames(): Names {
    const standard = standardNames()
    let names = standard
    for (const { name, count } of module.constants) names = declared(names, name, entry(Array.from({ length: count }, () => 0), 0), TOP)
    for (const name of module.variables) names = declared(names, name, entry([], 1), TOP)
    names = announced(names, module.recursive, TOP)
    for (const [index, definition] of [...module.definitions, undefined].entries()) {
      for (const statement of module.statements) {
        if (statement.after !== index) continue
        const level = visit(statement.formula, names)
        if (statement.assumed && level > 0) syntax('an assumption may read no variable', statement.formula.at)
        if (statement.name !== undefined) names = declared(names, statement.name, entry([], level), statement.formula.at)
      }
      if (definition !== undefined) names = defined(names, definition)
    }
    complete(names, module.recursive, TOP)
    // A replaced name keeps its place in the formulas that use it, so it may not speak about more than it did.
    for (const [name, by] of config.replaced) {
      const from = names.get(name)
      const to = names.get(by)
      if (standard.has(by)) refusal ??= { kind: 'Unsupported', feature: `${name} replaced by the standard operator ${by}`, at: undefined }
      else if (from === undefined || to === undefined) syntax(`the configuration replaces ${name} by ${by}, and one of them is not defined`, undefined)
      else if (from.params.length !== to.params.length) syntax(`${name} and ${by} take a different number of arguments`, undefined)
      else if (to.level > from.level) refusal ??= { kind: 'Unsupported', feature: `${name} replaced by a formula that reads a variable`, at: undefined }
    }
    return names
  }

  const known = (): number => [...learned.values()].reduce<number>((sum, level) => sum + level, 0)
  let before = 0
  let names: Names
  do {
    before = known()
    names = globalNames()
  } while (known() > before)
  return { names, levelOf: (expr: Expr): Level => visit(expr, names), refusal: (): Refusal | undefined => refusal }
}

/** What a check would need and this checker does not evaluate, found through every definition that `roots` use. */
const missingIn = (roots: ReadonlyArray<Expr>, definitions: ReadonlyMap<string, Definition>): Refusal | undefined => {
  const seen = new Set<string>()
  const look = (expr: Expr): Refusal | undefined => {
    if (expr.kind === 'Later') return { kind: 'Unsupported', feature: expr.feature, at: expr.at }
    if (expr.kind === 'Fair') return { kind: 'Unsupported', feature: 'fairness in a property', at: expr.at }
    if (expr.kind === 'Name' && !seen.has(expr.name)) {
      const body = definitions.get(expr.name)?.body
      if (body === undefined && LATER.has(expr.name)) return { kind: 'Unsupported', feature: `the operator ${expr.name}`, at: expr.at }
      seen.add(expr.name)
      const missing = body === undefined ? undefined : look(body)
      if (missing !== undefined) return missing
    }
    return first(childrenOf(expr), look)
  }
  return first(roots, look)
}

const first = <A, B>(items: ReadonlyArray<A>, find: (item: A) => B | undefined): B | undefined => {
  for (const item of items) {
    const found = find(item)
    if (found !== undefined) return found
  }
  return undefined
}

const refused = (why: Refusal): Read<never> => ({ kind: 'Refused', why })

const named = (name: string): Expr => ({ kind: 'Name', name, args: [], at: TOP })

const argumentsFor = (definition: Definition): ReadonlyArray<Expr> => definition.params.map((param) => named(param.name))

/** The definitions, with each replaced name standing for the one that replaces it. */
const definitionsOf = (module: Module, config: Config): ReadonlyMap<string, Definition> => {
  const definitions = new Map(module.definitions.map((definition) => [definition.name, definition]))
  for (const statement of module.statements) {
    if (statement.name !== undefined) {
      definitions.set(statement.name, { name: statement.name, params: [], body: statement.formula, self: false, at: statement.formula.at })
    }
  }
  const replacing = [...config.replaced].flatMap(([name, by]) => {
    const target = definitions.get(by) ?? (config.constants.has(by) ? { name: by, params: [], body: named(by), self: false, at: TOP } : undefined)
    return target === undefined ? [] : [[name, { ...target, name, body: { ...named(by), args: argumentsFor(target) }, self: false }] as const]
  })
  return new Map([...definitions, ...replacing])
}

const constantProblem = (module: Module, config: Config): Refusal | undefined => {
  const unset = module.constants.find(({ name }) => !config.replaced.has(name) && !config.constants.has(name))
  if (unset !== undefined) return { kind: 'Syntax', message: `the configuration gives the constant ${unset.name} no value`, at: undefined }
  const extra = [...config.constants.keys()].find((name) => !module.constants.some((constant) => constant.name === name && constant.count === 0))
  return extra === undefined ? undefined : { kind: 'Unsupported', feature: `a value for ${extra}, which is not a constant without parameters`, at: undefined }
}

/** Joins a module and its configuration into a plan, or says why they cannot be checked. */
export const planOf = ({ module, config, order }: { readonly module: Module; readonly config: Config; readonly order: Order }): Read<Plan> => {
  const resolver = resolverOf({ module, config })
  const why = resolver.refusal()
  if (why !== undefined) return refused(why)
  const problem = constantProblem(module, config)
  if (problem !== undefined) return refused(problem)
  const definitions = definitionsOf(module, config)
  const roots = [config.init, config.next, config.specification, ...config.invariants, ...config.properties]
  const unknown = roots.find((name) => name !== undefined && definitions.get(name)?.params.length !== 0)
  if (unknown !== undefined) return refused({ kind: 'Syntax', message: `the module defines no formula ${unknown}`, at: undefined })

  /** The parts of a conjunction, with the definitions in it opened as far as they speak about a whole behavior. */
  const partsOf = (expr: Expr): ReadonlyArray<Expr> => {
    if (expr.kind === 'Op' && expr.op === 'and') return expr.args.flatMap(partsOf)
    const body = expr.kind === 'Name' && expr.args.length === 0 ? definitions.get(expr.name)?.body : undefined
    return body === undefined || resolver.levelOf(body) < 3 ? [expr] : partsOf(body)
  }
  const isFair = (expr: Expr): boolean =>
    expr.kind === 'Fair' || (expr.kind === 'Forall' && partsOf(expr.body).every(isFair)) || (expr.kind === 'Op' && expr.op === 'and' && expr.args.every(isFair))

  const required: Array<Claim> = []
  let behavior: Plan['behavior']
  if (config.specification !== undefined) {
    const name = config.specification
    if (config.init !== undefined || config.next !== undefined) {
      return refused({ kind: 'Syntax', message: 'the configuration gives both SPECIFICATION and INIT or NEXT', at: undefined })
    }
    // Fairness says what must happen in the end. It removes no state and no step, so these checks do not need it.
    const parts = partsOf(named(name)).filter((part) => !isFair(part))
    const steps = parts.flatMap((part) => part.kind === 'Always' ? [part] : [])
    const [step] = steps
    const starts = parts.filter((part) => part.kind !== 'Always')
    if (steps.length !== 1 || step?.of.kind !== 'Square' || starts.length === 0 || starts.some((part) => resolver.levelOf(part) === 3)) {
      return refused({ kind: 'Unsupported', feature: 'a specification that is not Init /\\ [][Next]_vars with fairness', at: undefined })
    }
    required.push(...starts.filter((part) => resolver.levelOf(part) === 0).map((formula) => ({ name, formula })))
    behavior = { init: { kind: 'Op', op: 'and', args: starts, at: TOP }, next: step.of.action }
  } else if (config.init !== undefined && config.next !== undefined) {
    behavior = { init: named(config.init), next: named(config.next) }
    if (resolver.levelOf(behavior.init) === 0) required.push({ name: config.init, formula: behavior.init })
  } else if (module.variables.length > 0 || config.init !== undefined || config.next !== undefined) {
    return refused({ kind: 'Unsupported', feature: 'a configuration without INIT and NEXT, or SPECIFICATION', at: undefined })
  }
  if (behavior !== undefined) {
    if (module.variables.length === 0) return refused({ kind: 'Unsupported', feature: 'a behavior of a module with no variables', at: undefined })
    if (resolver.levelOf(behavior.init) > 1) return refused({ kind: 'Syntax', message: 'the first states may not depend on a next state', at: undefined })
    if (resolver.levelOf(behavior.next) > 2) return refused({ kind: 'Syntax', message: 'a step may not speak about a whole behavior', at: undefined })
  }

  const assumptions = module.statements.filter((statement) => statement.assumed).map(({ name, formula }) => ({ name: name ?? 'ASSUME', formula }))
  const invariants: Array<Claim> = []
  for (const name of config.invariants) {
    if (resolver.levelOf(named(name)) > 1) return refused({ kind: 'Syntax', message: `the invariant ${name} must be about one state`, at: undefined })
    invariants.push({ name, formula: named(name) })
  }
  const starts: Array<Claim> = []
  const steps: Array<Claim> = []
  for (const name of config.properties) {
    for (const part of partsOf(named(name))) {
      if (part.kind === 'Always' && part.of.kind === 'Square') steps.push({ name, formula: part.of })
      else if (part.kind === 'Always' && resolver.levelOf(part.of) < 2) invariants.push({ name, formula: part.of })
      else if (part.kind !== 'Always' && resolver.levelOf(part) < 2) starts.push({ name, formula: part })
      else return refused(missingIn([part], definitions) ?? { kind: 'Unsupported', feature: `the temporal property ${name}`, at: part.at })
    }
  }
  const claims = [...required, ...assumptions, ...invariants, ...starts, ...steps].map((claim) => claim.formula)
  const missing = missingIn([...(behavior === undefined ? [] : [behavior.init, behavior.next]), ...claims], definitions)
  if (missing !== undefined) return refused(missing)
  const isSettled = (claim: Claim): boolean => resolver.levelOf(claim.formula) === 0
  const fixed = new Map<string, Value | Fault | undefined>()
  for (const definition of definitions.values()) {
    if (definition.params.length === 0 && resolver.levelOf(named(definition.name)) === 0) fixed.set(definition.name, undefined)
  }
  return {
    kind: 'Read',
    value: {
      model: { order, variables: new Map(module.variables.map((name, index) => [name, index])), constants: config.constants, definitions, fixed },
      behavior,
      required,
      assumptions,
      settled: invariants.filter(isSettled),
      invariants,
      starts,
      steps,
      checkDeadlock: config.checkDeadlock,
    },
  }
}
