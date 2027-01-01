---- MODULE ReplacedNumbers ----
EXTENDS Naturals
CONSTANTS Procs, Limit
VARIABLE held
Small == 0..3
Two == 2
TypeOK == held \in [Procs -> Nat]
Init == held = [p \in Procs |-> 0]
Next == \E p \in Procs : held' = [held EXCEPT ![p] = (@ + 1) % (Limit + 1)]
====
