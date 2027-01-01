---- MODULE ManyStatesOneBroken ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..299 /\ y = 0
Next == y' = (y + 1) % 3 /\ x' = (x * 7 + y) % 300
Inv == x # 250 \/ y # 2
====
