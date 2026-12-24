---- MODULE instance_assumption_time_stest ----

\* K is a constant module, so c can be replaced by y.  The instance of the
\* assumption CA is not a fact.  Citing it needs a proof, here from y = 0, so it
\* holds now, but not always.
\* The theorem is false for y = 0 now and y = 1 at the next state.

EXTENDS TLAPS

---- MODULE K ----
CONSTANT c
ASSUME CA == c = 0
====

VARIABLE y

INSTANCE K WITH c <- y

THEOREM ASSUME y = 0 PROVE [](y = 0)
BY CA, PTL

====
