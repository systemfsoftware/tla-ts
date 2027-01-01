---- MODULE box_next_stutter_action ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Inv == x = 0
A == x' = 1
Next == [A]_x
====

