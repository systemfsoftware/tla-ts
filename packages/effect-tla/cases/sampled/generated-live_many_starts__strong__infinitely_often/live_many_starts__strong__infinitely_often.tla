---- MODULE live_many_starts__strong__infinitely_often ----
EXTENDS Integers
VARIABLE x
Next == x' = (x + 1) % 3
Spec == x \in 0..2 /\ [][Next]_x /\ SF_x(Next)
Prop == []<>(x = 0)
====

