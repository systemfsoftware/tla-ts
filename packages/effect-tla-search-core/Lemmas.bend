# Facts about whole numbers that the proofs of the search core use.
import Base

# The goal itself when `b` is true, and nothing to prove when it is false. Rewriting with
# `False{} == True{}` through it closes a case that cannot happen.
def When(b: Bool, goal: Type) -> Type:
  match b:
    case True{}:
      goal
    case False{}:
      Unit

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero(p))

def add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ(p, b))

def add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add_assoc(p, b, c))

def add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ(b, p)))

# a + (b + c) is b + (a + c).
def add_swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
      Equal.cong(Nat, Nat, x => Nat.add(x, c), Nat.add(a, b), Nat.add(b, a), add_comm(a, b)),
      add_assoc(b, a, c)))

def min_sub(a: Nat, b: Nat) -> {Nat.add(Nat.min(a, b), Nat.sub(a, b)) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n++ap 1n++bp:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.min(ap, bp), Nat.sub(ap, bp)), ap, min_sub(ap, bp))

def eq_sound(a: Nat, b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++bp:
      %e : When(_, {0n == 1n+bp : Nat})
      Unit{}
    case 1n++ap 0n:
      %e : When(_, {1n+ap == 0n : Nat})
      Unit{}
    case 1n++ap 1n++bp:
      Equal.cong(Nat, Nat, x => 1n+x, ap, bp, eq_sound(ap, bp, e))

def and_left(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def and_right(a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      %e : When(_, {b == True{} : Bool})
      Unit{}

def lt_add(a: Nat, b: Nat, +m: Nat, e: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(b, m)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      %e : When(_, {Nat.is_lt(0n, m) == True{} : Bool})
      Unit{}
    case 0n 1n+bp:
      {==}
    case 1n++ap 0n:
      %e : When(_, {Nat.is_lt(1n+ap, m) == True{} : Bool})
      Unit{}
    case 1n++ap 1n++bp:
      lt_add(ap, bp, m, e)

def lt_more(a: Nat, +m: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n+m)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      lt_more(p, m)

def lt_not_eq(a: Nat, b: Nat, e: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      %e : When(_, {Nat.is_eq(0n, 0n) == False{} : Bool})
      Unit{}
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      {==}
    case 1n++ap 1n++bp:
      lt_not_eq(ap, bp, e)
