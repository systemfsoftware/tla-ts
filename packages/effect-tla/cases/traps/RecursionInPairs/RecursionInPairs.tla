---- MODULE RecursionInPairs ----
EXTENDS Naturals
VARIABLE x
RECURSIVE A(_), B(_)
A(n) == IF n = 0 THEN 0 ELSE B(n - 1)
B(n) == x + A(n - 1)
D == A(2)
Init == x = 0
Next == x < 4 /\ x' = D + 1
Inv == x < 3
====
