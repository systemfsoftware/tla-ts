---- MODULE stats_invariant ----
EXTENDS TLC, Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == PrintT(LET s == TLCGet("stats") IN [q |-> s.queue, d |-> s.distinct, i |-> s.initial, g |-> s.generated, m |-> s.diameter, w |-> s.worker])
====

