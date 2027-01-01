---- MODULE OperatorsPassedOn ----
EXTENDS Naturals, Sequences
VARIABLES x, q
Do(Act(_), v) == Act(v)
SetX(v) == x' = v
Init == x = 0 /\ q = <<<<1, 1, 2>>, <<>>>>
Next == \/ x < 2 /\ Do(SetX, x + 1) /\ UNCHANGED q
        \/ x = 2 /\ Do(LAMBDA v : x' = v, 0) /\ q' = [q EXCEPT ![1] = IF Len(@) = 0 THEN @ ELSE SelectSeq(@, LAMBDA m : m # Head(@))]
Inv == Len(q[1]) # 1
====
