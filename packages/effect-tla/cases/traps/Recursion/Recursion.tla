---- MODULE Recursion ----
EXTENDS Naturals, FiniteSets
VARIABLE s
RECURSIVE Sum(_)
Sum(t) == IF t = {} THEN 0 ELSE LET e == CHOOSE i \in t : \A j \in t : i <= j IN e + Sum(t \ {e})
half[n \in 0..10] == IF n < 2 THEN 0 ELSE 1 + half[n - 2]
Init == s = {}
Next == \E i \in (1..4) \ s : s' = s \cup {i}
Inv == Sum(s) < 10 /\ half[Cardinality(s)] * 2 <= Cardinality(s)
====
