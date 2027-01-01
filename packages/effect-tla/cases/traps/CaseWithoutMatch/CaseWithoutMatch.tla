---- MODULE CaseWithoutMatch ----
VARIABLE x
Init == x = 0
Next == x' = 0
Inv == CASE x = 1 -> TRUE
====
