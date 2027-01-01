---- MODULE UnchangedConstant ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
C == 1
Next == UNCHANGED C /\ x' = 1
====
