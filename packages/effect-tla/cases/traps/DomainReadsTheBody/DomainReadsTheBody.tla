---- MODULE DomainReadsTheBody ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = x - 1
Inv == DOMAIN [i \in {x} |-> 1 \div i] = {x}
====
