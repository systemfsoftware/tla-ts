---- MODULE model_values_by_name_token ----
EXTENDS Integers
CONSTANT mvb, mva
Test == (CHOOSE x \in {mva, mvb} : TRUE) = mvb
ASSUME Test
====

