---- MODULE ChooseFromNothing ----
VARIABLE x
Init == x = CHOOSE y \in {} : TRUE
Next == x' = x
====
