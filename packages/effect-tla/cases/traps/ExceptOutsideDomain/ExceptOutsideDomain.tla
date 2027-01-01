---- MODULE ExceptOutsideDomain ----
VARIABLE f
Init == f = [x \in {1} |-> "a"]
Next == f' = [f EXCEPT ![2] = "b"]
Inv == 2 \notin DOMAIN f
====
