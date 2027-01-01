---- MODULE json_trace_no_violation ----
EXTENDS _JsonTrace, TLC, Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3

====

