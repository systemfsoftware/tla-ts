---- MODULE OldValueInSets ----
EXTENDS Naturals
VARIABLE s
Init == s = <<{1, 2, 3}, {}>>
Next == \/ s' = [s EXCEPT ![1] = {m \in @ : m > 1}]
        \/ s' = [s EXCEPT ![2] = IF \E m \in @ : m > 1 THEN {} ELSE @ \cup {n + 1 : n \in @} \cup {1}]
Inv == s[2] # {1, 2}
====
