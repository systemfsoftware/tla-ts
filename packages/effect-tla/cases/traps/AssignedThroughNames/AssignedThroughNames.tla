---- MODULE AssignedThroughNames ----
EXTENDS Naturals
VARIABLES x, y
Set(v, e) == v' = e
Later == x'
Init == x = 0 /\ y = 0
Next == /\ LET n == (x + 1) % 3 IN Later = n
        /\ CASE x = 0 -> Set(y, 1) [] OTHER -> \A i \in {1, 2} : Set(y, y)
Inv == y = 0 \/ y = 1
====
