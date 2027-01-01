---- MODULE ChoiceOfFunctions ----
VARIABLE x
Init == \/ x = CHOOSE f \in {[i \in {1, 2} |-> 1], [i \in {1, 3} |-> 0]} : TRUE
        \/ x = CHOOSE r \in [b : {1, 2}, a : {1, 2}] : r.a # r.b
Next == UNCHANGED x
Inv == TRUE
====
