---- MODULE ImpossibleSpecification ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
No == FALSE
Next == x' = x
Spec == Init /\ No /\ [][Next]_x
====
