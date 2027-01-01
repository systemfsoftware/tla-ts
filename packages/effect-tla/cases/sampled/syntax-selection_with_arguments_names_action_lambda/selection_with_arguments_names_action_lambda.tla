---- MODULE selection_with_arguments_names_action_lambda ----
EXTENDS Naturals
VARIABLE x
Def(i) == x' = x + i /\ TRUE
Init == x = 0
Next == Def(5)!1
Inv == x < 2
====

