# The search of a state graph, as numbers only. Every new state gets the next number, so the
# states not yet handed out are the numbers from `cursor` on, `ready` of them. The host keeps
# the states and decides whether a value is new; this core hands out ranges of numbers, takes
# back how many new states exploring a range found, and says when nothing is left.
import Base

# A range handed to a worker: `size` numbers from `first`.
type Claim is Data:
  Claim{first: Nat, size: Nat}

type Search is Data:
  Search{cursor: Nat, ready: Nat, open: +List<Claim>}

type Claimed is Data:
  Nothing{}
  Handed{claim: Claim, search: Search}

type Settled is Data:
  NotOpen{}
  Settled{search: Search}

# One thing the host reports. EXTERNAL_INPUT
type Report is Data:
  Ask{limit: Nat}
  Explored{claim: Claim, fresh: Nat}

# The ranges left after one is taken out, or nothing when it was not there.
type Taken is Data:
  Missing{}
  Taken{rest: +List<Claim>}

def start(initial: Nat) -> Search:
  Search{0n, initial, Nil{}}

# How many states have a number.
def found(s: Search) -> Nat:
  match s:
    case Search{cursor, ready, open}:
      (cursor + ready : Nat)

def claim_from(+cursor: Nat, ready: Nat, limit: Nat, open: +List<Claim>) -> Claimed:
  match ready limit:
    case 0n _:
      Nothing{}
    case 1n+rp 0n:
      Nothing{}
    case 1n++rp 1n++lp:
      +size = (1n + Nat.min(rp, lp) : Nat)
      Handed{Claim{cursor, size}, Search{(cursor + size : Nat), Nat.sub(rp, lp), Claim{cursor, size} <> open}}

def claim(s: Search, limit: Nat) -> Claimed:
  match s:
    case Search{+cursor, ready, open}:
      claim_from(cursor, ready, limit, open)

def same(a: Claim, b: Claim) -> Bool:
  match a b:
    case Claim{af, as} Claim{bf, bs}:
      Bool.and(Nat.is_eq(af, bf), Nat.is_eq(as, bs))

def put_back(c: Claim, t: Taken) -> Taken:
  match t:
    case Missing{}:
      Missing{}
    case Taken{rest}:
      Taken{c <> rest}

def take_when(hit: Bool, c: Claim, rest: +List<Claim>, later: Taken) -> Taken:
  match hit:
    case True{}:
      Taken{rest}
    case False{}:
      put_back(c, later)

def take(open: +List<Claim>, +done: Claim) -> Taken:
  match open:
    case Nil{}:
      Missing{}
    case Con{+c, +rest}:
      take_when(same(c, done), c, rest, take(rest, done))

def settle_with(t: Taken, cursor: Nat, ready: Nat, fresh: Nat) -> Settled:
  match t:
    case Missing{}:
      NotOpen{}
    case Taken{rest}:
      Settled{Search{cursor, (ready + fresh : Nat), rest}}

def settle(s: Search, done: Claim, fresh: Nat) -> Settled:
  match s:
    case Search{cursor, ready, open}:
      settle_with(take(open, done), cursor, ready, fresh)

def nothing_left(ready: Nat, open: +List<Claim>) -> Bool:
  match ready open:
    case 0n Nil{}:
      True{}
    case 0n Con{c, rest}:
      False{}
    case 1n+rp _:
      False{}

def finished(s: Search) -> Bool:
  match s:
    case Search{cursor, ready, open}:
      nothing_left(ready, open)

def after_claim(c: Claimed, s: Search) -> Search:
  match c:
    case Nothing{}:
      s
    case Handed{claim, search}:
      search

def after_settle(r: Settled, s: Search) -> Search:
  match r:
    case NotOpen{}:
      s
    case Settled{search}:
      search

# The search after a report; a report that is refused changes nothing.
def step(+s: Search, report: Report) -> Search:
  match report:
    case Ask{limit}:
      after_claim(claim(s, limit), s)
    case Explored{claim, fresh}:
      after_settle(settle(s, claim, fresh), s)

def run_from(reports: +List<Report>, s: Search) -> Search:
  match reports:
    case Nil{}:
      s
    case Con{r, rest}:
      run_from(rest, step(s, r))

def run(s: Search, reports: +List<Report>) -> Search:
  run_from(reports, s)

def claim_in(c: Claimed) -> +List<Claim>:
  match c:
    case Nothing{}:
      Nil{}
    case Handed{claim, search}:
      [claim]

def handed_by(s: Search, report: Report) -> +List<Claim>:
  match report:
    case Ask{limit}:
      claim_in(claim(s, limit))
    case Explored{claim, fresh}:
      Nil{}

def join(a: +List<Claim>, b: +List<Claim>) -> +List<Claim>:
  match a:
    case Nil{}:
      b
    case Con{c, rest}:
      c <> join(rest, b)

def handed_from(reports: +List<Report>, +s: Search) -> +List<Claim>:
  match reports:
    case Nil{}:
      Nil{}
    case Con{+r, rest}:
      join(handed_by(s, r), handed_from(rest, step(s, r)))

# Every range handed out over a run, in order.
def handed(s: Search, reports: +List<Report>) -> +List<Claim>:
  handed_from(reports, s)

def claim_when(r: Settled, c: Claim) -> +List<Claim>:
  match r:
    case NotOpen{}:
      Nil{}
    case Settled{search}:
      [c]

def accepted_by(s: Search, report: Report) -> +List<Claim>:
  match report:
    case Ask{limit}:
      Nil{}
    case Explored{+claim, fresh}:
      claim_when(settle(s, claim, fresh), claim)

def accepted_from(reports: +List<Report>, +s: Search) -> +List<Claim>:
  match reports:
    case Nil{}:
      Nil{}
    case Con{+r, rest}:
      join(accepted_by(s, r), accepted_from(rest, step(s, r)))

# Every range accepted back over a run, in order.
def accepted(s: Search, reports: +List<Report>) -> +List<Claim>:
  accepted_from(reports, s)

def fresh_when(r: Settled, fresh: Nat) -> Nat:
  match r:
    case NotOpen{}:
      0n
    case Settled{search}:
      fresh

def fresh_by(s: Search, report: Report) -> Nat:
  match report:
    case Ask{limit}:
      0n
    case Explored{claim, +fresh}:
      fresh_when(settle(s, claim, fresh), fresh)

def fresh_from(reports: +List<Report>, +s: Search) -> Nat:
  match reports:
    case Nil{}:
      0n
    case Con{+r, rest}:
      (fresh_by(s, r) + fresh_from(rest, step(s, r)) : Nat)

# The new states reported by the accepted ranges over a run.
def fresh_total(s: Search, reports: +List<Report>) -> Nat:
  fresh_from(reports, s)

def upto_from(count: Nat, +first: Nat) -> +List<Nat>:
  match count:
    case 0n:
      Nil{}
    case 1n+p:
      first <> upto_from(p, (1n + first : Nat))

# The `count` numbers from `first` up.
def upto(first: Nat, count: Nat) -> +List<Nat>:
  upto_from(count, first)

def join_numbers(a: +List<Nat>, b: +List<Nat>) -> +List<Nat>:
  match a:
    case Nil{}:
      b
    case Con{n, rest}:
      n <> join_numbers(rest, b)

def numbers_of(c: Claim) -> +List<Nat>:
  match c:
    case Claim{first, size}:
      upto_from(size, first)

# The numbers of a list of ranges, in order.
def numbers(claims: +List<Claim>) -> +List<Nat>:
  match claims:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      join_numbers(numbers_of(c), numbers(rest))

def size_of(c: Claim) -> Nat:
  match c:
    case Claim{first, size}:
      size

# How many numbers the ranges hold together.
def size_total(claims: +List<Claim>) -> Nat:
  match claims:
    case Nil{}:
      0n
    case Con{c, rest}:
      (size_of(c) + size_total(rest) : Nat)
