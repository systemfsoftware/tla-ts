---- MODULE tuple_and_enum_function ----
EXTENDS Integers
VARIABLE x
Init == \/ x = <<1, 2>>
        \/ x = [i \in {2, 1} |-> i]
Next == UNCHANGED x
====

