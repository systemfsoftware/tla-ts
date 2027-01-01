---- MODULE let_forced_before_assign ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == LET v == x' + 1 IN v = 2 /\ x' = 1
====

