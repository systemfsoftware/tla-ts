---- MODULE InfiniteParts ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {1}
Next == UNCHANGED x
Inv == /\ ~IsFiniteSet(SUBSET Nat)
       /\ ~IsFiniteSet([a : Nat])
       /\ ~IsFiniteSet(Nat \X x)
       /\ ~IsFiniteSet([x -> Nat])
       /\ IsFiniteSet([x -> SUBSET x])
       /\ "none" \in Nat \cup {"none"}
====
