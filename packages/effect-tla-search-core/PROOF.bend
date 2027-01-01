# The proofs of LAWS.bend.
import Base
import ./Core.bend as Core
import ./LAWS.bend as Laws
import ./Lemmas.bend as Lemmas

def cursor_of(s: Core.Search) -> Nat:
  match s:
    case Core.Search{cursor, ready, open}:
      cursor

def open_of(s: Core.Search) -> +List<Core.Claim>:
  match s:
    case Core.Search{cursor, ready, open}:
      open

# Numbers up to a point, then the numbers after it, are the numbers up to the end.
def upto_join(n: Nat, +m: Nat, +first: Nat) -> {Core.join_numbers(Core.upto_from(n, first), Core.upto_from(m, Nat.add(first, n))) == Core.upto_from(Nat.add(n, m), first) : +List<Nat>}:
  match n:
    case 0n:
      Equal.cong(Nat, +List<Nat>, x => Core.upto_from(m, x), Nat.add(first, 0n), first, Lemmas.add_zero(first))
    case 1n++p:
      %Equal.sym(Nat, Nat.add(first, 1n+p), 1n+Nat.add(first, p), Lemmas.add_succ(first, p)) : {first <> Core.join_numbers(Core.upto_from(p, 1n+first), Core.upto_from(m, _)) == first <> Core.upto_from(Nat.add(p, m), 1n+first) : +List<Nat>}
      Equal.cong(+List<Nat>, +List<Nat>, x => first <> x, Core.join_numbers(Core.upto_from(p, 1n+first), Core.upto_from(m, 1n+Nat.add(first, p))), Core.upto_from(Nat.add(p, m), 1n+first), upto_join(p, m, 1n+first))

# Taking a range back never moves the cursor.
def settle_cursor(t: Core.Taken, +cursor: Nat, ready: Nat, +fresh: Nat, before: Nat, open: +List<Core.Claim>) -> {cursor_of(Core.after_settle(Core.settle_with(t, cursor, ready, fresh), Core.Search{cursor, before, open})) == cursor : Nat}:
  match t:
    case Core.Missing{}:
      {==}
    case Core.Taken{rest}:
      {==}

def Contiguous(claims: +List<Core.Claim>, first: Nat) -> Type:
  {Core.numbers(claims) == Core.upto_from(Core.size_total(claims), first) : +List<Nat>}

def contiguous_ask(+cursor: Nat, ready: Nat, limit: Nat, +open: +List<Core.Claim>, +later: +List<Core.Claim>, +whole: Nat, e: {Core.numbers(later) == Core.upto_from(Core.size_total(later), cursor_of(Core.after_claim(Core.claim_from(cursor, ready, limit, open), Core.Search{cursor, whole, open}))) : +List<Nat>}) -> {Core.numbers(Core.join(Core.claim_in(Core.claim_from(cursor, ready, limit, open)), later)) == Core.upto_from(Core.size_total(Core.join(Core.claim_in(Core.claim_from(cursor, ready, limit, open)), later)), cursor) : +List<Nat>}:
  match ready limit:
    case 0n _:
      e
    case 1n+rp 0n:
      e
    case 1n++rp 1n++lp:
      %Equal.sym(+List<Nat>, Core.numbers(later), Core.upto_from(Core.size_total(later), Nat.add(cursor, 1n+Nat.min(rp, lp))), e) : {Core.join_numbers(Core.upto_from(1n+Nat.min(rp, lp), cursor), _) == Core.upto_from(Nat.add(1n+Nat.min(rp, lp), Core.size_total(later)), cursor) : +List<Nat>}
      upto_join(1n+Nat.min(rp, lp), Core.size_total(later), cursor)

def contiguous_step(s: Core.Search, r: Core.Report, +later: +List<Core.Claim>, e: {Core.numbers(later) == Core.upto_from(Core.size_total(later), cursor_of(Core.step(s, r))) : +List<Nat>}) -> {Core.numbers(Core.join(Core.handed_by(s, r), later)) == Core.upto_from(Core.size_total(Core.join(Core.handed_by(s, r), later)), cursor_of(s)) : +List<Nat>}:
  match s r:
    case Core.Search{+cursor, +ready, +open} Core.Ask{+limit}:
      contiguous_ask(cursor, ready, limit, open, later, ready, e)
    case Core.Search{+cursor, +ready, +open} Core.Explored{+claim, +fresh}:
      %settle_cursor(Core.take(open, claim), cursor, ready, fresh, ready, open) : {Core.numbers(later) == Core.upto_from(Core.size_total(later), _) : +List<Nat>}
      e

def contiguous(reports: +List<Core.Report>, +s: Core.Search) -> {Core.numbers(Core.handed_from(reports, s)) == Core.upto_from(Core.size_total(Core.handed_from(reports, s)), cursor_of(s)) : +List<Nat>}:
  match reports:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      contiguous_step(s, r, Core.handed_from(rest, Core.step(s, r)), contiguous(rest, Core.step(s, r)))

def handed_numbers_contiguous_from_zero(+initial: Nat, +reports: +List<Core.Report>) -> {Core.numbers(Core.handed(Core.start(initial), reports)) == Core.upto(0n, Core.size_total(Core.handed(Core.start(initial), reports))) : +List<Nat>}:
  contiguous(reports, Core.start(initial))

def Laws.handed_numbers_contiguous_from_zero(initial, reports):
  handed_numbers_contiguous_from_zero(initial, reports)

# A report adds to the count exactly the new states it was accepted with.
def found_ask(+cursor: Nat, ready: Nat, limit: Nat, +open: +List<Core.Claim>) -> {Core.found(Core.after_claim(Core.claim_from(cursor, ready, limit, open), Core.Search{cursor, ready, open})) == Nat.add(Nat.add(cursor, ready), 0n) : Nat}:
  match ready limit:
    case 0n _:
      Equal.sym(Nat, Nat.add(Nat.add(cursor, 0n), 0n), Nat.add(cursor, 0n), Lemmas.add_zero(Nat.add(cursor, 0n)))
    case 1n++rp 0n:
      Equal.sym(Nat, Nat.add(Nat.add(cursor, 1n+rp), 0n), Nat.add(cursor, 1n+rp), Lemmas.add_zero(Nat.add(cursor, 1n+rp)))
    case 1n++rp 1n++lp:
      Equal.trans(Nat, Nat.add(Nat.add(cursor, 1n+Nat.min(rp, lp)), Nat.sub(rp, lp)), Nat.add(cursor, 1n+rp), Nat.add(Nat.add(cursor, 1n+rp), 0n),
        Equal.trans(Nat, Nat.add(Nat.add(cursor, 1n+Nat.min(rp, lp)), Nat.sub(rp, lp)), Nat.add(cursor, 1n+Nat.add(Nat.min(rp, lp), Nat.sub(rp, lp))), Nat.add(cursor, 1n+rp),
          Lemmas.add_assoc(cursor, 1n+Nat.min(rp, lp), Nat.sub(rp, lp)),
          Equal.cong(Nat, Nat, x => Nat.add(cursor, 1n+x), Nat.add(Nat.min(rp, lp), Nat.sub(rp, lp)), rp, Lemmas.min_sub(rp, lp))),
        Equal.sym(Nat, Nat.add(Nat.add(cursor, 1n+rp), 0n), Nat.add(cursor, 1n+rp), Lemmas.add_zero(Nat.add(cursor, 1n+rp))))

def found_settle(t: Core.Taken, +cursor: Nat, +ready: Nat, +fresh: Nat, +open: +List<Core.Claim>) -> {Core.found(Core.after_settle(Core.settle_with(t, cursor, ready, fresh), Core.Search{cursor, ready, open})) == Nat.add(Nat.add(cursor, ready), Core.fresh_when(Core.settle_with(t, cursor, ready, fresh), fresh)) : Nat}:
  match t:
    case Core.Missing{}:
      Equal.sym(Nat, Nat.add(Nat.add(cursor, ready), 0n), Nat.add(cursor, ready), Lemmas.add_zero(Nat.add(cursor, ready)))
    case Core.Taken{rest}:
      Equal.sym(Nat, Nat.add(Nat.add(cursor, ready), fresh), Nat.add(cursor, Nat.add(ready, fresh)), Lemmas.add_assoc(cursor, ready, fresh))

def found_step(s: Core.Search, r: Core.Report) -> {Core.found(Core.step(s, r)) == Nat.add(Core.found(s), Core.fresh_by(s, r)) : Nat}:
  match s r:
    case Core.Search{+cursor, +ready, +open} Core.Ask{+limit}:
      found_ask(cursor, ready, limit, open)
    case Core.Search{+cursor, +ready, +open} Core.Explored{+claim, +fresh}:
      found_settle(Core.take(open, claim), cursor, ready, fresh, open)

def found_run(reports: +List<Core.Report>, +s: Core.Search) -> {Core.found(Core.run_from(reports, s)) == Nat.add(Core.found(s), Core.fresh_from(reports, s)) : Nat}:
  match reports:
    case Nil{}:
      Equal.sym(Nat, Nat.add(Core.found(s), 0n), Core.found(s), Lemmas.add_zero(Core.found(s)))
    case Con{+r, +rest}:
      +next = Core.step(s, r)
      Equal.trans(Nat, Core.found(Core.run_from(rest, next)), Nat.add(Core.found(next), Core.fresh_from(rest, next)), Nat.add(Core.found(s), Nat.add(Core.fresh_by(s, r), Core.fresh_from(rest, next))),
        found_run(rest, next),
        Equal.trans(Nat, Nat.add(Core.found(next), Core.fresh_from(rest, next)), Nat.add(Nat.add(Core.found(s), Core.fresh_by(s, r)), Core.fresh_from(rest, next)), Nat.add(Core.found(s), Nat.add(Core.fresh_by(s, r), Core.fresh_from(rest, next))),
          Equal.cong(Nat, Nat, x => Nat.add(x, Core.fresh_from(rest, next)), Core.found(next), Nat.add(Core.found(s), Core.fresh_by(s, r)), found_step(s, r)),
          Lemmas.add_assoc(Core.found(s), Core.fresh_by(s, r), Core.fresh_from(rest, next))))

def found_equals_initial_plus_accepted_fresh(+initial: Nat, +reports: +List<Core.Report>) -> {Core.found(Core.run(Core.start(initial), reports)) == (initial + Core.fresh_total(Core.start(initial), reports) : Nat) : Nat}:
  found_run(reports, Core.start(initial))

def Laws.found_equals_initial_plus_accepted_fresh(initial, reports):
  found_equals_initial_plus_accepted_fresh(initial, reports)

def size_join(a: +List<Core.Claim>, +b: +List<Core.Claim>) -> {Core.size_total(Core.join(a, b)) == Nat.add(Core.size_total(a), Core.size_total(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(Nat, Nat.add(Core.size_of(c), Core.size_total(Core.join(rest, b))), Nat.add(Core.size_of(c), Nat.add(Core.size_total(rest), Core.size_total(b))), Nat.add(Nat.add(Core.size_of(c), Core.size_total(rest)), Core.size_total(b)),
        Equal.cong(Nat, Nat, x => Nat.add(Core.size_of(c), x), Core.size_total(Core.join(rest, b)), Nat.add(Core.size_total(rest), Core.size_total(b)), size_join(rest, b)),
        Equal.sym(Nat, Nat.add(Nat.add(Core.size_of(c), Core.size_total(rest)), Core.size_total(b)), Nat.add(Core.size_of(c), Nat.add(Core.size_total(rest), Core.size_total(b))), Lemmas.add_assoc(Core.size_of(c), Core.size_total(rest), Core.size_total(b))))

# The cursor moves by exactly what was handed out.
def cursor_ask(+cursor: Nat, ready: Nat, limit: Nat, +open: +List<Core.Claim>, +whole: Nat) -> {cursor_of(Core.after_claim(Core.claim_from(cursor, ready, limit, open), Core.Search{cursor, whole, open})) == Nat.add(cursor, Core.size_total(Core.claim_in(Core.claim_from(cursor, ready, limit, open)))) : Nat}:
  match ready limit:
    case 0n _:
      Equal.sym(Nat, Nat.add(cursor, 0n), cursor, Lemmas.add_zero(cursor))
    case 1n+rp 0n:
      Equal.sym(Nat, Nat.add(cursor, 0n), cursor, Lemmas.add_zero(cursor))
    case 1n++rp 1n++lp:
      Equal.cong(Nat, Nat, x => Nat.add(cursor, 1n+x), Nat.min(rp, lp), Nat.add(Nat.min(rp, lp), 0n), Equal.sym(Nat, Nat.add(Nat.min(rp, lp), 0n), Nat.min(rp, lp), Lemmas.add_zero(Nat.min(rp, lp))))

def cursor_step(s: Core.Search, r: Core.Report) -> {cursor_of(Core.step(s, r)) == Nat.add(cursor_of(s), Core.size_total(Core.handed_by(s, r))) : Nat}:
  match s r:
    case Core.Search{+cursor, +ready, +open} Core.Ask{+limit}:
      cursor_ask(cursor, ready, limit, open, ready)
    case Core.Search{+cursor, +ready, +open} Core.Explored{+claim, +fresh}:
      Equal.trans(Nat, cursor_of(Core.after_settle(Core.settle_with(Core.take(open, claim), cursor, ready, fresh), Core.Search{cursor, ready, open})), cursor, Nat.add(cursor, 0n),
        settle_cursor(Core.take(open, claim), cursor, ready, fresh, ready, open),
        Equal.sym(Nat, Nat.add(cursor, 0n), cursor, Lemmas.add_zero(cursor)))

def cursor_run(reports: +List<Core.Report>, +s: Core.Search) -> {cursor_of(Core.run_from(reports, s)) == Nat.add(cursor_of(s), Core.size_total(Core.handed_from(reports, s))) : Nat}:
  match reports:
    case Nil{}:
      Equal.sym(Nat, Nat.add(cursor_of(s), 0n), cursor_of(s), Lemmas.add_zero(cursor_of(s)))
    case Con{+r, +rest}:
      +next = Core.step(s, r)
      +mine = Core.size_total(Core.handed_by(s, r))
      +later = Core.size_total(Core.handed_from(rest, next))
      %Equal.sym(Nat, Core.size_total(Core.join(Core.handed_by(s, r), Core.handed_from(rest, next))), Nat.add(mine, later), size_join(Core.handed_by(s, r), Core.handed_from(rest, next))) : {cursor_of(Core.run_from(rest, next)) == Nat.add(cursor_of(s), _) : Nat}
      Equal.trans(Nat, cursor_of(Core.run_from(rest, next)), Nat.add(cursor_of(next), later), Nat.add(cursor_of(s), Nat.add(mine, later)),
        cursor_run(rest, next),
        Equal.trans(Nat, Nat.add(cursor_of(next), later), Nat.add(Nat.add(cursor_of(s), mine), later), Nat.add(cursor_of(s), Nat.add(mine, later)),
          Equal.cong(Nat, Nat, x => Nat.add(x, later), cursor_of(next), Nat.add(cursor_of(s), mine), cursor_step(s, r)),
          Lemmas.add_assoc(cursor_of(s), mine, later)))

def same_size(c: Core.Claim, d: Core.Claim, e: {Core.same(c, d) == True{} : Bool}) -> {Core.size_of(c) == Core.size_of(d) : Nat}:
  match c d:
    case Core.Claim{+cf, +cs} Core.Claim{+df, +ds}:
      Lemmas.eq_sound(cs, ds, Lemmas.and_right(Nat.is_eq(cf, df), Nat.is_eq(cs, ds), e))

# What is left after a range is taken out holds that many numbers fewer.
def Smaller(t: Core.Taken, open: +List<Core.Claim>, done: Core.Claim) -> Type:
  match t:
    case Core.Missing{}:
      Unit
    case Core.Taken{rest}:
      {Core.size_total(open) == Nat.add(Core.size_of(done), Core.size_total(rest)) : Nat}

def smaller_back(t: Core.Taken, +c: Core.Claim, +rest: +List<Core.Claim>, +done: Core.Claim, ih: Smaller(t, rest, done)) -> Smaller(Core.put_back(c, t), c <> rest, done):
  match t:
    case Core.Missing{}:
      Unit{}
    case Core.Taken{+left}:
      Equal.trans(Nat, Nat.add(Core.size_of(c), Core.size_total(rest)), Nat.add(Core.size_of(c), Nat.add(Core.size_of(done), Core.size_total(left))), Nat.add(Core.size_of(done), Nat.add(Core.size_of(c), Core.size_total(left))),
        Equal.cong(Nat, Nat, x => Nat.add(Core.size_of(c), x), Core.size_total(rest), Nat.add(Core.size_of(done), Core.size_total(left)), ih),
        Lemmas.add_swap(Core.size_of(c), Core.size_of(done), Core.size_total(left)))

def smaller_when(hit: Bool, +c: Core.Claim, +rest: +List<Core.Claim>, later: Core.Taken, +done: Core.Claim, e: {Core.same(c, done) == hit : Bool}, ih: Smaller(later, rest, done)) -> Smaller(Core.take_when(hit, c, rest, later), c <> rest, done):
  match hit:
    case True{}:
      Equal.cong(Nat, Nat, x => Nat.add(x, Core.size_total(rest)), Core.size_of(c), Core.size_of(done), same_size(c, done, e))
    case False{}:
      smaller_back(later, c, rest, done, ih)

def smaller(open: +List<Core.Claim>, +done: Core.Claim) -> Smaller(Core.take(open, done), open, done):
  match open:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      smaller_when(Core.same(c, done), c, rest, Core.take(rest, done), done, {==}, smaller(rest, done))

# What a report hands out and leaves open is what it gives back and leaves open.
def balance_ask(+cursor: Nat, ready: Nat, limit: Nat, +open: +List<Core.Claim>, +whole: Nat) -> {Nat.add(Core.size_total(Core.claim_in(Core.claim_from(cursor, ready, limit, open))), Core.size_total(open)) == Core.size_total(open_of(Core.after_claim(Core.claim_from(cursor, ready, limit, open), Core.Search{cursor, whole, open}))) : Nat}:
  match ready limit:
    case 0n _:
      {==}
    case 1n+rp 0n:
      {==}
    case 1n++rp 1n++lp:
      Equal.cong(Nat, Nat, x => 1n+Nat.add(x, Core.size_total(open)), Nat.add(Nat.min(rp, lp), 0n), Nat.min(rp, lp), Lemmas.add_zero(Nat.min(rp, lp)))

def balance_settle(t: Core.Taken, +cursor: Nat, +ready: Nat, +fresh: Nat, +open: +List<Core.Claim>, +done: Core.Claim, e: Smaller(t, open, done)) -> {Core.size_total(open) == Nat.add(Core.size_total(Core.claim_when(Core.settle_with(t, cursor, ready, fresh), done)), Core.size_total(open_of(Core.after_settle(Core.settle_with(t, cursor, ready, fresh), Core.Search{cursor, ready, open})))) : Nat}:
  match t:
    case Core.Missing{}:
      {==}
    case Core.Taken{+rest}:
      %Equal.sym(Nat, Nat.add(Core.size_of(done), 0n), Core.size_of(done), Lemmas.add_zero(Core.size_of(done))) : {Core.size_total(open) == Nat.add(_, Core.size_total(rest)) : Nat}
      e

def balance_step(s: Core.Search, r: Core.Report) -> {Nat.add(Core.size_total(Core.handed_by(s, r)), Core.size_total(open_of(s))) == Nat.add(Core.size_total(Core.accepted_by(s, r)), Core.size_total(open_of(Core.step(s, r)))) : Nat}:
  match s r:
    case Core.Search{+cursor, +ready, +open} Core.Ask{+limit}:
      balance_ask(cursor, ready, limit, open, ready)
    case Core.Search{+cursor, +ready, +open} Core.Explored{+claim, +fresh}:
      balance_settle(Core.take(open, claim), cursor, ready, fresh, open, claim, smaller(open, claim))

def balance_run(reports: +List<Core.Report>, +s: Core.Search) -> {Nat.add(Core.size_total(Core.handed_from(reports, s)), Core.size_total(open_of(s))) == Nat.add(Core.size_total(Core.accepted_from(reports, s)), Core.size_total(open_of(Core.run_from(reports, s)))) : Nat}:
  match reports:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +next = Core.step(s, r)
      +h = Core.size_total(Core.handed_by(s, r))
      +a = Core.size_total(Core.accepted_by(s, r))
      +hs = Core.size_total(Core.handed_from(rest, next))
      +as = Core.size_total(Core.accepted_from(rest, next))
      +o = Core.size_total(open_of(s))
      +on = Core.size_total(open_of(next))
      +end = Core.size_total(open_of(Core.run_from(rest, next)))
      %Equal.sym(Nat, Core.size_total(Core.join(Core.handed_by(s, r), Core.handed_from(rest, next))), Nat.add(h, hs), size_join(Core.handed_by(s, r), Core.handed_from(rest, next))) : {Nat.add(_, o) == Nat.add(Core.size_total(Core.join(Core.accepted_by(s, r), Core.accepted_from(rest, next))), end) : Nat}
      %Equal.sym(Nat, Core.size_total(Core.join(Core.accepted_by(s, r), Core.accepted_from(rest, next))), Nat.add(a, as), size_join(Core.accepted_by(s, r), Core.accepted_from(rest, next))) : {Nat.add(Nat.add(h, hs), o) == Nat.add(_, end) : Nat}
      Equal.trans(Nat, Nat.add(Nat.add(h, hs), o), Nat.add(hs, Nat.add(h, o)), Nat.add(Nat.add(a, as), end),
        Equal.trans(Nat, Nat.add(Nat.add(h, hs), o), Nat.add(h, Nat.add(hs, o)), Nat.add(hs, Nat.add(h, o)), Lemmas.add_assoc(h, hs, o), Lemmas.add_swap(h, hs, o)),
        Equal.trans(Nat, Nat.add(hs, Nat.add(h, o)), Nat.add(hs, Nat.add(a, on)), Nat.add(Nat.add(a, as), end),
          Equal.cong(Nat, Nat, x => Nat.add(hs, x), Nat.add(h, o), Nat.add(a, on), balance_step(s, r)),
          Equal.trans(Nat, Nat.add(hs, Nat.add(a, on)), Nat.add(a, Nat.add(hs, on)), Nat.add(Nat.add(a, as), end),
            Lemmas.add_swap(hs, a, on),
            Equal.trans(Nat, Nat.add(a, Nat.add(hs, on)), Nat.add(a, Nat.add(as, end)), Nat.add(Nat.add(a, as), end),
              Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(hs, on), Nat.add(as, end), balance_run(rest, next)),
              Equal.sym(Nat, Nat.add(Nat.add(a, as), end), Nat.add(a, Nat.add(as, end)), Lemmas.add_assoc(a, as, end))))))

def pair_up(+a: Nat, +b: Nat, +c: Nat, e: {a == c : Nat}, f: {b == c : Nat}) -> {(a, b) == (c, c) : Nat & Nat}:
  %e : {(a, b) == (_, c) : Nat & Nat}
  %f : {(a, b) == (a, _) : Nat & Nat}
  {==}

def Agreed(handed: Nat, accepted: Nat, total: Nat) -> Type:
  {(handed, accepted) == (total, total) : Nat & Nat}

def finish_at(+cursor: Nat, ready: Nat, open: +List<Core.Claim>, +handed: Nat, +accepted: Nat, e: {Core.nothing_left(ready, open) == True{} : Bool}, +c: {cursor == handed : Nat}, b: {Nat.add(handed, 0n) == Nat.add(accepted, Core.size_total(open)) : Nat}) -> {(handed, accepted) == (Nat.add(cursor, ready), Nat.add(cursor, ready)) : Nat & Nat}:
  match ready open:
    case 0n Nil{}:
      +up = Equal.trans(Nat, handed, cursor, Nat.add(cursor, 0n), Equal.sym(Nat, cursor, handed, c), Equal.sym(Nat, Nat.add(cursor, 0n), cursor, Lemmas.add_zero(cursor)))
      pair_up(handed, accepted, Nat.add(cursor, 0n), up,
        Equal.trans(Nat, accepted, Nat.add(accepted, 0n), Nat.add(cursor, 0n),
          Equal.sym(Nat, Nat.add(accepted, 0n), accepted, Lemmas.add_zero(accepted)),
          Equal.trans(Nat, Nat.add(accepted, 0n), Nat.add(handed, 0n), Nat.add(cursor, 0n),
            Equal.sym(Nat, Nat.add(handed, 0n), Nat.add(accepted, 0n), b),
            Equal.trans(Nat, Nat.add(handed, 0n), handed, Nat.add(cursor, 0n), Lemmas.add_zero(handed), up))))
    case 0n Con{+x, +rest}:
      %e : Lemmas.When(_, Agreed(handed, accepted, Nat.add(cursor, 0n)))
      Unit{}
    case 1n++rp _:
      %e : Lemmas.When(_, Agreed(handed, accepted, Nat.add(cursor, 1n+rp)))
      Unit{}

def finish(last: Core.Search, +handed: Nat, +accepted: Nat, e: {Core.finished(last) == True{} : Bool}, c: {cursor_of(last) == handed : Nat}, b: {Nat.add(handed, 0n) == Nat.add(accepted, Core.size_total(open_of(last))) : Nat}) -> {(handed, accepted) == (Core.found(last), Core.found(last)) : Nat & Nat}:
  match last:
    case Core.Search{+cursor, ready, open}:
      finish_at(cursor, ready, open, handed, accepted, e, c, b)

def finished_accounts_for_all_found(+initial: Nat, +reports: +List<Core.Report>, eq: {Core.finished(Core.run(Core.start(initial), reports)) == True{} : Bool}) -> {(Core.size_total(Core.handed(Core.start(initial), reports)), Core.size_total(Core.accepted(Core.start(initial), reports))) == (Core.found(Core.run(Core.start(initial), reports)), Core.found(Core.run(Core.start(initial), reports))) : Nat & Nat}:
  finish(Core.run_from(reports, Core.start(initial)), Core.size_total(Core.handed_from(reports, Core.start(initial))), Core.size_total(Core.accepted_from(reports, Core.start(initial))), eq, cursor_run(reports, Core.start(initial)), balance_run(reports, Core.start(initial)))

def Laws.finished_accounts_for_all_found(initial, reports, eq):
  finished_accounts_for_all_found(initial, reports, eq)

def refused_claim(c: Core.Claimed, +s: Core.Search, e: {c == Core.Nothing{} : Core.Claimed}) -> {Core.after_claim(c, s) == s : Core.Search}:
  %Equal.sym(Core.Claimed, c, Core.Nothing{}, e) : {Core.after_claim(_, s) == s : Core.Search}
  {==}

def refused_ask_changes_nothing(+initial: Nat, +reports: +List<Core.Report>, +limit: Nat, eq: {Core.claim(Core.run(Core.start(initial), reports), limit) == Core.Nothing{} : Core.Claimed}) -> {Core.step(Core.run(Core.start(initial), reports), Core.Ask{limit}) == Core.run(Core.start(initial), reports) : Core.Search}:
  refused_claim(Core.claim(Core.run(Core.start(initial), reports), limit), Core.run(Core.start(initial), reports), eq)

def Laws.refused_ask_changes_nothing(initial, reports, limit, eq):
  refused_ask_changes_nothing(initial, reports, limit, eq)

def refused_settle(r: Core.Settled, +s: Core.Search, e: {r == Core.NotOpen{} : Core.Settled}) -> {Core.after_settle(r, s) == s : Core.Search}:
  %Equal.sym(Core.Settled, r, Core.NotOpen{}, e) : {Core.after_settle(_, s) == s : Core.Search}
  {==}

def refused_explored_changes_nothing(+initial: Nat, +reports: +List<Core.Report>, +done: Core.Claim, +fresh: Nat, eq: {Core.settle(Core.run(Core.start(initial), reports), done, fresh) == Core.NotOpen{} : Core.Settled}) -> {Core.step(Core.run(Core.start(initial), reports), Core.Explored{done, fresh}) == Core.run(Core.start(initial), reports) : Core.Search}:
  refused_settle(Core.settle(Core.run(Core.start(initial), reports), done, fresh), Core.run(Core.start(initial), reports), eq)

def Laws.refused_explored_changes_nothing(initial, reports, done, fresh, eq):
  refused_explored_changes_nothing(initial, reports, done, fresh, eq)

def IsNothing(c: Core.Claimed) -> Type:
  match c:
    case Core.Nothing{}:
      Empty
    case Core.Handed{claim, search}:
      Unit

def Laws.claim_progresses_when_ready_and_nonzero_limit(cursor, ready_pred, open, limit_pred):
  e => 
    %e : IsNothing(_)
    Unit{}

# Every open range is in the list once, and starts before the cursor. From that, a range that
# was taken out is not there a second time.
def first_of(c: Core.Claim) -> Nat:
  match c:
    case Core.Claim{first, size}:
      first

def Absent(t: Core.Taken, +x: Core.Claim) -> Type:
  match t:
    case Core.Missing{}:
      Unit
    case Core.Taken{rest}:
      {Core.take(rest, x) == Core.Missing{} : Core.Taken}

def Distinct(open: +List<Core.Claim>) -> Data:
  match open:
    case Nil{}:
      Unit
    case Con{+c, +rest}:
      +Sigma<{Core.take(rest, c) == Core.Missing{} : Core.Taken}, _ => Distinct(rest)>

def DistinctLeft(t: Core.Taken) -> Data:
  match t:
    case Core.Missing{}:
      Unit
    case Core.Taken{rest}:
      Distinct(rest)

def Below(open: +List<Core.Claim>, +k: Nat) -> Data:
  match open:
    case Nil{}:
      Unit
    case Con{+c, +rest}:
      +Sigma<{Nat.is_lt(first_of(c), k) == True{} : Bool}, _ => Below(rest, k)>

def BelowLeft(t: Core.Taken, +k: Nat) -> Data:
  match t:
    case Core.Missing{}:
      Unit
    case Core.Taken{rest}:
      Below(rest, k)

def WhenMissing(t: Core.Taken, goal: Type) -> Type:
  match t:
    case Core.Missing{}:
      goal
    case Core.Taken{rest}:
      Unit

def missing_join(hit: Bool, later: Core.Taken, +c: Core.Claim, +rest: +List<Core.Claim>, e: {hit == False{} : Bool}, f: {later == Core.Missing{} : Core.Taken}) -> {Core.take_when(hit, c, rest, later) == Core.Missing{} : Core.Taken}:
  %Equal.sym(Bool, hit, False{}, e) : {Core.take_when(_, c, rest, later) == Core.Missing{} : Core.Taken}
  %Equal.sym(Core.Taken, later, Core.Missing{}, f) : {Core.put_back(c, _) == Core.Missing{} : Core.Taken}
  {==}

def missing_miss(hit: Bool, later: Core.Taken, +c: Core.Claim, +rest: +List<Core.Claim>, e: {Core.take_when(hit, c, rest, later) == Core.Missing{} : Core.Taken}) -> {hit == False{} : Bool}:
  match hit:
    case True{}:
      %e : WhenMissing(_, {True{} == False{} : Bool})
      Unit{}
    case False{}:
      {==}

def missing_later(hit: Bool, later: Core.Taken, +c: Core.Claim, +rest: +List<Core.Claim>, e: {Core.take_when(hit, c, rest, later) == Core.Missing{} : Core.Taken}) -> {later == Core.Missing{} : Core.Taken}:
  match hit later:
    case True{} +t:
      %e : WhenMissing(_, {t == Core.Missing{} : Core.Taken})
      Unit{}
    case False{} Core.Missing{}:
      {==}
    case False{} Core.Taken{+left}:
      %e : WhenMissing(_, {Core.Taken{left} == Core.Missing{} : Core.Taken})
      Unit{}

def absent_when(hit: Bool, +c: Core.Claim, +rest: +List<Core.Claim>, later: Core.Taken, +x: Core.Claim, +miss: {Core.same(c, x) == False{} : Bool}, e: {Core.take(rest, x) == Core.Missing{} : Core.Taken}, ih: Absent(later, x)) -> Absent(Core.take_when(hit, c, rest, later), x):
  match hit later:
    case True{} _:
      e
    case False{} Core.Missing{}:
      Unit{}
    case False{} Core.Taken{+left}:
      missing_join(Core.same(c, x), Core.take(left, x), c, left, miss, ih)

# Taking one range out does not bring another one in.
def absent_stays(open: +List<Core.Claim>, +done: Core.Claim, +x: Core.Claim, +e: {Core.take(open, x) == Core.Missing{} : Core.Taken}) -> Absent(Core.take(open, done), x):
  match open:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      +later = missing_later(Core.same(c, x), Core.take(rest, x), c, rest, e)
      absent_when(Core.same(c, done), c, rest, Core.take(rest, done), x, missing_miss(Core.same(c, x), Core.take(rest, x), c, rest, e), later, absent_stays(rest, done, x, later))

def same_claim(c: Core.Claim, d: Core.Claim, +e: {Core.same(c, d) == True{} : Bool}) -> {c == d : Core.Claim}:
  match c d:
    case Core.Claim{+cf, +cs} Core.Claim{+df, +ds}:
      %Lemmas.eq_sound(cf, df, Lemmas.and_left(Nat.is_eq(cf, df), Nat.is_eq(cs, ds), e)) : {Core.Claim{cf, cs} == Core.Claim{_, ds} : Core.Claim}
      %Lemmas.eq_sound(cs, ds, Lemmas.and_right(Nat.is_eq(cf, df), Nat.is_eq(cs, ds), e)) : {Core.Claim{cf, cs} == Core.Claim{cf, _} : Core.Claim}
      {==}

def gone_when(hit: Bool, +c: Core.Claim, +rest: +List<Core.Claim>, later: Core.Taken, +done: Core.Claim, h: {Core.same(c, done) == hit : Bool}, e: {Core.take(rest, c) == Core.Missing{} : Core.Taken}, ih: Absent(later, done)) -> Absent(Core.take_when(hit, c, rest, later), done):
  match hit later:
    case True{} _:
      %same_claim(c, done, h) : {Core.take(rest, _) == Core.Missing{} : Core.Taken}
      e
    case False{} Core.Missing{}:
      Unit{}
    case False{} Core.Taken{+left}:
      missing_join(Core.same(c, done), Core.take(left, done), c, left, h, ih)

def gone(open: +List<Core.Claim>, +done: Core.Claim, d: Distinct(open)) -> Absent(Core.take(open, done), done):
  match open:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      (e, more) = d
      gone_when(Core.same(c, done), c, rest, Core.take(rest, done), done, {==}, e, gone(rest, done, more))

def distinct_when(hit: Bool, +c: Core.Claim, +rest: +List<Core.Claim>, later: Core.Taken, whole: Distinct(rest), kept: Absent(later, c), ih: DistinctLeft(later)) -> DistinctLeft(Core.take_when(hit, c, rest, later)):
  match hit later:
    case True{} _:
      whole
    case False{} Core.Missing{}:
      Unit{}
    case False{} Core.Taken{+left}:
      (kept, ih)

def distinct_take(open: +List<Core.Claim>, +done: Core.Claim, d: Distinct(open)) -> DistinctLeft(Core.take(open, done)):
  match open:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      (e, +more) = d
      distinct_when(Core.same(c, done), c, rest, Core.take(rest, done), more, absent_stays(rest, done, c, e), distinct_take(rest, done, more))

def below_when(hit: Bool, +c: Core.Claim, +rest: +List<Core.Claim>, later: Core.Taken, +k: Nat, e: {Nat.is_lt(first_of(c), k) == True{} : Bool}, whole: Below(rest, k), ih: BelowLeft(later, k)) -> BelowLeft(Core.take_when(hit, c, rest, later), k):
  match hit later:
    case True{} _:
      whole
    case False{} Core.Missing{}:
      Unit{}
    case False{} Core.Taken{+left}:
      (e, ih)

def below_take(open: +List<Core.Claim>, +done: Core.Claim, +k: Nat, b: Below(open, k)) -> BelowLeft(Core.take(open, done), k):
  match open:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      (e, +more) = b
      below_when(Core.same(c, done), c, rest, Core.take(rest, done), k, e, more, below_take(rest, done, k, more))

def below_more(open: +List<Core.Claim>, +k: Nat, +m: Nat, b: Below(open, k)) -> Below(open, Nat.add(k, m)):
  match open:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      (e, more) = b
      (Lemmas.lt_add(first_of(c), k, m, e), below_more(rest, k, m, more))

def other_first(c: Core.Claim, +k: Nat, +size: Nat, e: {Nat.is_lt(first_of(c), k) == True{} : Bool}) -> {Core.same(c, Core.Claim{k, size}) == False{} : Bool}:
  match c:
    case Core.Claim{+first, +held}:
      %Equal.sym(Bool, Nat.is_eq(first, k), False{}, Lemmas.lt_not_eq(first, k, e)) : {Bool.and(_, Nat.is_eq(held, size)) == False{} : Bool}
      {==}

def below_absent(open: +List<Core.Claim>, +k: Nat, +size: Nat, b: Below(open, k)) -> {Core.take(open, Core.Claim{k, size}) == Core.Missing{} : Core.Taken}:
  match open:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      (e, more) = b
      missing_join(Core.same(c, Core.Claim{k, size}), Core.take(rest, Core.Claim{k, size}), c, rest, other_first(c, k, size, e), below_absent(rest, k, size, more))

def Sound(s: Core.Search) -> Data:
  match s:
    case Core.Search{+cursor, ready, +open}:
      +Sigma<Distinct(open), _ => Below(open, cursor)>

def sound_ask(+cursor: Nat, ready: Nat, limit: Nat, +open: +List<Core.Claim>, +whole: Nat, i: +Sigma<Distinct(open), _ => Below(open, cursor)>) -> Sound(Core.after_claim(Core.claim_from(cursor, ready, limit, open), Core.Search{cursor, whole, open})):
  match ready limit:
    case 0n _:
      i
    case 1n+rp 0n:
      i
    case 1n++rp 1n++lp:
      (d, +b) = i
      +size = {1n+Nat.min(rp, lp) : Nat}
      ((below_absent(open, cursor, size, b), d), (Lemmas.lt_more(cursor, Nat.min(rp, lp)), below_more(open, cursor, size, b)))

def sound_settle(t: Core.Taken, +cursor: Nat, +ready: Nat, +fresh: Nat, +open: +List<Core.Claim>, i: +Sigma<Distinct(open), _ => Below(open, cursor)>, d: DistinctLeft(t), b: BelowLeft(t, cursor)) -> Sound(Core.after_settle(Core.settle_with(t, cursor, ready, fresh), Core.Search{cursor, ready, open})):
  match t:
    case Core.Missing{}:
      i
    case Core.Taken{+rest}:
      (d, b)

def sound_step(s: Core.Search, r: Core.Report, +i: Sound(s)) -> Sound(Core.step(s, r)):
  match s r:
    case Core.Search{+cursor, +ready, +open} Core.Ask{+limit}:
      sound_ask(cursor, ready, limit, open, ready, i)
    case Core.Search{+cursor, +ready, +open} Core.Explored{+claim, +fresh}:
      (d, b) = i
      sound_settle(Core.take(open, claim), cursor, ready, fresh, open, i, distinct_take(open, claim, d), below_take(open, claim, cursor, b))

def sound_run(reports: +List<Core.Report>, +s: Core.Search, i: Sound(s)) -> Sound(Core.run_from(reports, s)):
  match reports:
    case Nil{}:
      i
    case Con{+r, +rest}:
      sound_run(rest, Core.step(s, r), sound_step(s, r, i))

def settle_again(r: Core.Settled, done: Core.Claim, fresh: Nat) -> Core.Settled:
  match r:
    case Core.NotOpen{}:
      Core.NotOpen{}
    case Core.Settled{search}:
      Core.settle(search, done, fresh)

def refused_twice(t: Core.Taken, +cursor: Nat, +ready: Nat, +fresh1: Nat, +fresh2: Nat, +done: Core.Claim, a: Absent(t, done)) -> {settle_again(Core.settle_with(t, cursor, ready, fresh1), done, fresh2) == Core.NotOpen{} : Core.Settled}:
  match t:
    case Core.Missing{}:
      {==}
    case Core.Taken{+rest}:
      %Equal.sym(Core.Taken, Core.take(rest, done), Core.Missing{}, a) : {Core.settle_with(_, cursor, Nat.add(ready, fresh1), fresh2) == Core.NotOpen{} : Core.Settled}
      {==}

def settled_twice(s: Core.Search, +done: Core.Claim, +fresh1: Nat, +fresh2: Nat, i: Sound(s)) -> {settle_again(Core.settle(s, done, fresh1), done, fresh2) == Core.NotOpen{} : Core.Settled}:
  match s:
    case Core.Search{+cursor, +ready, +open}:
      (d, b) = i
      refused_twice(Core.take(open, done), cursor, ready, fresh1, fresh2, done, gone(open, done, d))

def no_range_accepted_twice(+initial: Nat, +reports: +List<Core.Report>, +done: Core.Claim, +fresh1: Nat, +fresh2: Nat, +next: Core.Search, eq: {Core.settle(Core.run(Core.start(initial), reports), done, fresh1) == Core.Settled{next} : Core.Settled}) -> {Core.settle(next, done, fresh2) == Core.NotOpen{} : Core.Settled}:
  %eq : {settle_again(_, done, fresh2) == Core.NotOpen{} : Core.Settled}
  settled_twice(Core.run_from(reports, Core.start(initial)), done, fresh1, fresh2, sound_run(reports, Core.start(initial), (Unit{}, Unit{})))

def Laws.no_range_accepted_twice(initial, reports, done, fresh1, fresh2, next, eq):
  no_range_accepted_twice(initial, reports, done, fresh1, fresh2, next, eq)
