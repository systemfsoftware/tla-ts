---- MODULE NumberOrNothing ----
EXTENDS Integers
CONSTANT Nil
VARIABLES held, left
TypeOK == /\ held \in Nat \cup {Nil}
          /\ left \in {n \in Int : n >= 0} \ {7}
          /\ left \in 0..2000000
Init == held = Nil /\ left = 3
Next == \/ left > 0 /\ left' = left - 1 /\ held' = left
        \/ left = 0 /\ UNCHANGED <<held, left>>
====
