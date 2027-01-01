---- MODULE sf_through_constant_operator ----
EXTENDS Naturals
CONSTANT C(_)
VARIABLE x
vars == x
A == x' = x
P == x = 0
G(a) == SF_vars(A)
Init == x = 0
Next == x' = x
Inv == ENABLED C(1)
====

