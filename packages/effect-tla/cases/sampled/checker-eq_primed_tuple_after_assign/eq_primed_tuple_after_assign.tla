---- MODULE eq_primed_tuple_after_assign ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ y' = 1 /\ <<x, y>>' = <<1, 1>> /\ PrintT("kept")
====

