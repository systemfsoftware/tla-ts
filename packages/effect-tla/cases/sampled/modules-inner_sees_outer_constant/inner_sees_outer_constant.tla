---- MODULE inner_sees_outer_constant ----
CONSTANT c
---- MODULE I ----
B == c
====
INSTANCE I
Test == B = 7
====

