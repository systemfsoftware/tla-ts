import { type Cause, Schema } from 'effect'

const ReadFailureBase: Schema.Class<
  ReadFailure,
  Schema.TaggedStruct<'ReadFailure', {
    readonly source: Schema.Literals<readonly ['module', 'configuration']>
    readonly reason: Schema.String
    readonly line: Schema.optional<Schema.Finite>
    readonly column: Schema.optional<Schema.Finite>
  }>,
  Cause.YieldableError
> = Schema.TaggedError<ReadFailure>()('ReadFailure', {
  source: Schema.Literals(['module', 'configuration']),
  reason: Schema.String,
  line: Schema.optional(Schema.Finite),
  column: Schema.optional(Schema.Finite),
})

/** The module or its configuration is not valid. The place is missing when the fault has none, as for a name that is nowhere. */
export class ReadFailure extends ReadFailureBase {
  override get message(): string {
    return this.line === undefined ? `in the ${this.source}: ${this.reason}` : `in the ${this.source}, line ${this.line}, column ${this.column ?? 1}: ${this.reason}`
  }
}

const Trace: Schema.$Array<Schema.$Record<Schema.String, Schema.String>> = Schema.Array(Schema.Record(Schema.String, Schema.String))

const EvaluationFailureBase: Schema.Class<
  EvaluationFailure,
  Schema.TaggedStruct<'EvaluationFailure', { readonly reason: Schema.String; readonly trace: typeof Trace }>,
  Cause.YieldableError
> = Schema.TaggedError<EvaluationFailure>()('EvaluationFailure', { reason: Schema.String, trace: Trace })

/** The model itself is wrong: a formula has no value in a state it reaches. The trace leads to that state. */
export class EvaluationFailure extends EvaluationFailureBase {
  override get message(): string {
    return `${this.reason}, after ${this.trace.length} states`
  }
}

const SearchFailureBase: Schema.Class<
  SearchFailure,
  Schema.TaggedStruct<'SearchFailure', { readonly cause: Schema.Defect }>,
  Cause.YieldableError
> = Schema.TaggedError<SearchFailure>()('SearchFailure', { cause: Schema.Defect() })

/** The checker itself broke, so it found nothing out about the model. */
export class SearchFailure extends SearchFailureBase {
  override get message(): string {
    return 'the checker broke while it searched, and says nothing about the model'
  }
}

const RequestFailureBase: Schema.Class<
  RequestFailure,
  Schema.TaggedStruct<'RequestFailure', { readonly reason: Schema.String }>,
  Cause.YieldableError
> = Schema.TaggedError<RequestFailure>()('RequestFailure', { reason: Schema.String })

/** The check was asked for with a number it cannot use. */
export class RequestFailure extends RequestFailureBase {
  override get message(): string {
    return this.reason
  }
}

export type CheckFailure = RequestFailure | ReadFailure | EvaluationFailure | SearchFailure
