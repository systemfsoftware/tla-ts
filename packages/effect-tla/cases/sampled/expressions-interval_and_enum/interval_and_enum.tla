---- MODULE interval_and_enum ----
EXTENDS Integers
VARIABLE x
Init == \/ x = 1..3
        \/ x = {3, 2, 1}
Next == UNCHANGED x
====

