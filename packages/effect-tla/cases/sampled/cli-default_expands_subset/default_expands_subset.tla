---- MODULE default_expands_subset ----
EXTENDS Naturals
VARIABLE x
Init == x = SUBSET {1, 2}
Next == x' = x
Inv == x = {}
====

