---- MODULE ChoiceOfStrings ----
EXTENDS Sequences
CONSTANT S
VARIABLE x
A == "a"
Init == \/ x = CHOOSE s \in S : TRUE
        \/ x = CHOOSE s \in {"aa", "Len"} : TRUE
Next == UNCHANGED x
Inv == x # A
====
