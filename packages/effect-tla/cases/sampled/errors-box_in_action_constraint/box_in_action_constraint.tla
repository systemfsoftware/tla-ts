---- MODULE box_in_action_constraint ----
EXTENDS Naturals
VARIABLE x
vars == x
A == x' = x
P == x = 0
Init == x = 0
Next == x' = x
Prop == []P
====

