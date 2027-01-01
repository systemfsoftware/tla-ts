---- MODULE two_boxes ----
VARIABLE x
Init == x = 0
A == x' = x
B == x' = x
Spec == Init /\ [][A]_x /\ [][B]_x
====

