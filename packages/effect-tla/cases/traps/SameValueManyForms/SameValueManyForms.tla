---- MODULE SameValueManyForms ----
EXTENDS Naturals
VARIABLE x
Init == x = <<10, 20>>
Next == \/ x' = [i \in {2, 1} |-> i * 10]
        \/ x' = [a |-> 1, b |-> 2]
        \/ x' = [k \in {"b", "a"} |-> IF k = "a" THEN 1 ELSE 2]
Inv == /\ <<>> = [i \in {} |-> i]
       /\ <<10, 20>> = [i \in {1, 2} |-> i * 10]
       /\ [a |-> 1, b |-> 2] = [b |-> 2, a |-> 1]
====
