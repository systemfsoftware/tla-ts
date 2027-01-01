---- MODULE level_temporal_as_if_guard ----
VARIABLE v
A == IF []v THEN 1 ELSE 2
Init == v = 0
Next == v' = v
====

