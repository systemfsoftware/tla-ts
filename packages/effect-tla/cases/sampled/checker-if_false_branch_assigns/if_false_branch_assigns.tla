---- MODULE if_false_branch_assigns ----
EXTENDS Naturals, TLC
VARIABLE x
Next == UNCHANGED x
Init == IF FALSE THEN x = 1 ELSE x \in 2..3
====

