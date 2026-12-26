---- MODULE let_instance_in_definition_test ----

\* An INSTANCE inside a LET, before any theorem of the module. SANY does not
\* find a submodule there.

---- MODULE LetInstanceM ----
CONSTANT c
D(z) == \E b \in {c} : b # z
====

Y == LET I == INSTANCE LetInstanceM WITH c <- FALSE IN I!D(TRUE)

THEOREM Y
BY DEF Y

=====================================================
stderr: All 1 obligation proved
sany-rejects: Multiply-defined module
