---- MODULE parameterized_process_index ----
EXTENDS Naturals
---- MODULE Cell ----
VARIABLE v
Flip == v' = 1 - v
Stay == v' = v
====
VARIABLE f
C(p) == INSTANCE Cell WITH v <- f[p]
Init == f = [p \in {1, 2} |-> 0]
Next == \E p \in {1, 2} : f' = [f EXCEPT ![p] = 1 - @] /\ C(p)!Flip
Inv == f \in [{1, 2} -> {0, 1}]
====

