---- MODULE recursive_fairness_state_guard_overflows ----
EXTENDS Naturals
VARIABLE x
A == x < 2 /\ x' = x + 1
Prop == <>(x = 2)
RECURSIVE Fair
Fair == IF x = 0 THEN WF_x(A) ELSE Fair
Spec == x = 0 /\ [][A]_x /\ Fair
====

