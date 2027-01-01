---- MODULE AssignedInBranches ----
VARIABLE x
Init == x = 0
Next == \E y \in {1, 2} : IF y = 1 THEN x' = 1 ELSE x' \in {2}
Inv == x # 2
====
