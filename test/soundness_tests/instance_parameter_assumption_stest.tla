------ MODULE instance_parameter_assumption_stest --------

\* The theorem of an instance with a parameter holds under the assumption of
\* the module, here 2 = 1.

---- MODULE M ----
CONSTANT c
ASSUME A == c = 1
THEOREM T == c = 1
BY A
====

I(a) == INSTANCE M WITH c <- a

THEOREM 2 = 1
BY I(2)!T

==========================================================
