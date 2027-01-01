---- MODULE live_choice__weak__equivalence ----
EXTENDS Integers
VARIABLE x
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 1 /\ x' = 1
        \/ x = 2 /\ x' = 0
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 1) <=> <>(x = 2)
====

