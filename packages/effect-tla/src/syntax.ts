/** Where a piece of a module starts, counted from 1. */
export interface Place {
  readonly line: number
  readonly column: number
}

export interface Bind {
  readonly names: ReadonlyArray<string>
  /** Whether the names take apart one tuple of the set. If not, each name takes an item of its own. */
  readonly tuple: boolean
  readonly set: Expr
}

export type Step = { readonly kind: 'Index'; readonly index: Expr } | { readonly kind: 'Field'; readonly field: string }

export interface Update {
  readonly path: ReadonlyArray<Step>
  readonly value: Expr
}

export interface Arm {
  readonly when: Expr
  readonly result: Expr
}

/** A parameter. One with a count above 0 stands for an operator that takes that many arguments. */
export interface Param {
  readonly name: string
  readonly count: number
}

export interface Definition {
  readonly name: string
  readonly params: ReadonlyArray<Param>
  readonly body: Expr
  /** Whether it is written as `f[x \in S] == e`, whose body may read `f`. */
  readonly self: boolean
  readonly at: Place
}

export type Operator =
  | 'and' | 'or' | 'not' | 'implies' | 'iff'
  | 'eq' | 'ne' | 'in' | 'notin' | 'subseteq'
  | 'union' | 'intersect' | 'minus' | 'powerset' | 'flatten' | 'product' | 'domain'
  | 'plus' | 'subtract' | 'negate' | 'times' | 'div' | 'mod' | 'power' | 'range'
  | 'lt' | 'gt' | 'le' | 'ge'
  | 'concat' | 'single' | 'override'

/** What a formula is about: nothing that changes, one state, a step, or a whole behavior. */
export type Level = 0 | 1 | 2 | 3

type Shape =
  | { readonly kind: 'Number'; readonly value: number }
  | { readonly kind: 'Text'; readonly value: string }
  | { readonly kind: 'Truth'; readonly value: boolean }
  | { readonly kind: 'Name'; readonly name: string; readonly args: ReadonlyArray<Expr> }
  | { readonly kind: 'Prime'; readonly of: Expr }
  | { readonly kind: 'Op'; readonly op: Operator; readonly args: ReadonlyArray<Expr> }
  | { readonly kind: 'Apply'; readonly fn: Expr; readonly args: ReadonlyArray<Expr> }
  | { readonly kind: 'Field'; readonly of: Expr; readonly field: string }
  | { readonly kind: 'Tuple'; readonly items: ReadonlyArray<Expr> }
  | { readonly kind: 'Set'; readonly items: ReadonlyArray<Expr> }
  | { readonly kind: 'Filter'; readonly bind: Bind; readonly keep: Expr }
  | { readonly kind: 'Image'; readonly binds: ReadonlyArray<Bind>; readonly value: Expr }
  | { readonly kind: 'Function'; readonly binds: ReadonlyArray<Bind>; readonly value: Expr }
  | { readonly kind: 'FunctionSet'; readonly domain: Expr; readonly range: Expr }
  | { readonly kind: 'Record'; readonly fields: ReadonlyArray<readonly [string, Expr]> }
  | { readonly kind: 'RecordSet'; readonly fields: ReadonlyArray<readonly [string, Expr]> }
  | { readonly kind: 'Except'; readonly of: Expr; readonly updates: ReadonlyArray<Update> }
  | { readonly kind: 'Old' }
  | { readonly kind: 'Exists'; readonly binds: ReadonlyArray<Bind>; readonly body: Expr }
  | { readonly kind: 'Forall'; readonly binds: ReadonlyArray<Bind>; readonly body: Expr }
  | { readonly kind: 'Choose'; readonly bind: Bind; readonly body: Expr }
  | { readonly kind: 'If'; readonly test: Expr; readonly yes: Expr; readonly no: Expr }
  | { readonly kind: 'Case'; readonly arms: ReadonlyArray<Arm>; readonly other: Expr | undefined }
  | { readonly kind: 'Let'; readonly definitions: ReadonlyArray<Definition>; readonly recursive: ReadonlyArray<Param>; readonly body: Expr }
  /** An operator without a name, given to an operator that takes one. */
  | { readonly kind: 'Lambda'; readonly definition: Definition }
  /** An operator symbol given to an operator that takes one. */
  | { readonly kind: 'Symbol'; readonly op: Operator }
  | { readonly kind: 'Unchanged'; readonly of: Expr }
  | { readonly kind: 'Always'; readonly of: Expr }
  | { readonly kind: 'Square'; readonly action: Expr; readonly of: Expr }
  /** `WF_v(A)` or `SF_v(A)`: what must happen in the end. It changes no state that can be reached. */
  | { readonly kind: 'Fair'; readonly parts: ReadonlyArray<Expr> }
  /** Valid TLA+ that this checker reads and does not evaluate. It is refused where a check needs it. */
  | { readonly kind: 'Later'; readonly feature: string; readonly level: Level; readonly parts: ReadonlyArray<Expr> }

export type Expr = Shape & { readonly at: Place }

/** An assumption, which a check tests, or a theorem, which it only reads. */
export interface Statement {
  readonly name: string | undefined
  readonly formula: Expr
  readonly assumed: boolean
  /** How many definitions come before it, which are the ones it may use. */
  readonly after: number
}

const fieldValues = (fields: ReadonlyArray<readonly [string, Expr]>): ReadonlyArray<Expr> => fields.map(([, value]) => value)

/** The expressions written directly inside an expression. */
export const childrenOf = (expr: Expr): ReadonlyArray<Expr> => {
  switch (expr.kind) {
    case 'Number':
    case 'Text':
    case 'Truth':
    case 'Old':
    case 'Symbol':
      return []
    case 'Name':
    case 'Op':
      return expr.args
    case 'Prime':
    case 'Field':
    case 'Unchanged':
    case 'Always':
      return [expr.of]
    case 'Apply':
      return [expr.fn, ...expr.args]
    case 'Tuple':
    case 'Set':
      return expr.items
    case 'Filter':
      return [expr.bind.set, expr.keep]
    case 'Choose':
      return [expr.bind.set, expr.body]
    case 'Image':
    case 'Function':
      return [...expr.binds.map((bind) => bind.set), expr.value]
    case 'Exists':
    case 'Forall':
      return [...expr.binds.map((bind) => bind.set), expr.body]
    case 'FunctionSet':
      return [expr.domain, expr.range]
    case 'Record':
    case 'RecordSet':
      return fieldValues(expr.fields)
    case 'Except':
      return [
        expr.of,
        ...expr.updates.flatMap((update) => [...update.path.flatMap((step) => step.kind === 'Index' ? [step.index] : []), update.value]),
      ]
    case 'If':
      return [expr.test, expr.yes, expr.no]
    case 'Case':
      return [...expr.arms.flatMap((arm) => [arm.when, arm.result]), ...(expr.other === undefined ? [] : [expr.other])]
    case 'Let':
      return [...expr.definitions.map((definition) => definition.body), expr.body]
    case 'Lambda':
      return [expr.definition.body]
    case 'Square':
      return [expr.action, expr.of]
    case 'Fair':
    case 'Later':
      return expr.parts
  }
}

export interface Module {
  readonly name: string
  readonly extended: ReadonlyArray<string>
  readonly constants: ReadonlyArray<Param>
  readonly variables: ReadonlyArray<string>
  readonly definitions: ReadonlyArray<Definition>
  readonly statements: ReadonlyArray<Statement>
  /** Names that definitions may use before they are defined. */
  readonly recursive: ReadonlyArray<Param>
  /** Each name in the text, and each string, in the order they are written. */
  readonly words: { readonly names: ReadonlyArray<string>; readonly strings: ReadonlyArray<string> }
}

/** Why a module or a configuration file could not be read. */
export type Refusal =
  | { readonly kind: 'Syntax'; readonly message: string; readonly at: Place | undefined }
  | { readonly kind: 'Unsupported'; readonly feature: string; readonly at: Place | undefined }

export type Read<A> = { readonly kind: 'Read'; readonly value: A } | { readonly kind: 'Refused'; readonly why: Refusal }
