---- MODULE ReachedDivision ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = x - 1
Inv == 1 \div x > 0
====
