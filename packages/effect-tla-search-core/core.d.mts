// Types of the compiled search core. Numbers are whole and below 2^48; the compiled module
// throws past that.

export type List<T> = { readonly $: 'Nil' } | { readonly $: 'Con'; readonly head: T; readonly tail: List<T> }

export interface Claim {
  readonly $: 'Claim'
  readonly first: number
  readonly size: number
}

export interface Search {
  readonly $: 'Search'
  readonly cursor: number
  readonly ready: number
  readonly open: List<Claim>
}

export type Claimed =
  | { readonly $: 'Nothing' }
  | { readonly $: 'Handed'; readonly claim: Claim; readonly search: Search }

export type Settled = { readonly $: 'NotOpen' } | { readonly $: 'Settled'; readonly search: Search }

declare const core: {
  readonly start: (initial: number) => Search
  readonly found: (search: Search) => number
  readonly claim: (search: Search, limit: number) => Claimed
  readonly settle: (search: Search, done: Claim, fresh: number) => Settled
  readonly finished: (search: Search) => boolean
}

export default core
