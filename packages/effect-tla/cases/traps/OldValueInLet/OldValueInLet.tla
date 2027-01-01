---- MODULE OldValueInLet ----
EXTENDS Naturals, Sequences
VARIABLES x, y
g == <<100, 200>>
Twice(v) == v + v
Init == x = <<10, 0>> /\ y = 0
Next == /\ y < 3
        /\ y' = y + 1
        /\ x' = [x EXCEPT ![1] = LET was == @ IN [g EXCEPT ![1] = Twice(was)][1] - was,
                          ![2] = LET step == y IN Twice(step) + (LET step2 == step + y' IN step2)]
Inv == x[1] = 10 /\ x[2] < 8
====
