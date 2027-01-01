---- MODULE card_model_values ----
EXTENDS FiniteSets, Naturals
CONSTANT a, b
Test == Cardinality({a, b, a}) = 2
====

