---- MODULE state_function_read_violated ----
EXTENDS Naturals
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE v
Init0 == v = 0
Step == v' = (v + 1) % 3
Pos == v >= 0
Double == 2 * v
====
VARIABLE x
M == INSTANCE Counter WITH v <- x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == M!Double < 4
====

