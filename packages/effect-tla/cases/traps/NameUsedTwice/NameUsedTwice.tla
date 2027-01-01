---- MODULE NameUsedTwice ----
VARIABLE x
Init == x = 1
Next == x' = 1
Inv == (LET x == 2 IN x = 2) /\ (x = 1)
====
