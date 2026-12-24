---- MODULE instance_assumption_time_named_stest ----

\* Like instance_assumption_time_stest, with a named instance.
\* The theorem is false for y = 0 now and y = 1 at the next state.

EXTENDS TLAPS

---- MODULE K ----
CONSTANT c
ASSUME CA == c = 0
====

VARIABLE y

M == INSTANCE K WITH c <- y

THEOREM ASSUME y = 0 PROVE [](y = 0)
BY M!CA, PTL DEF M!CA

====
\* tlapm does not import the name of the assumption from SANY
sany-rejects: Invalid definition reference in BY proof
