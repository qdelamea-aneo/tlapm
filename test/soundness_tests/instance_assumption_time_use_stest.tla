---- MODULE instance_assumption_time_use_stest ----

\* Like instance_assumption_time_stest, with a USE step after a SUFFICES step.
\* The theorem is false for y = 0 now and y = 1 at the next state.

EXTENDS TLAPS

---- MODULE K ----
CONSTANT c
ASSUME CA == c = 0
====

VARIABLE y

INSTANCE K WITH c <- y

THEOREM y = 0 => [](y = 0)
<1>1. SUFFICES ASSUME y = 0 PROVE [](y = 0)
  OBVIOUS
<1>2. y = 0
  BY <1>1
<1> USE <1>2, CA
<1> QED
  BY PTL

====
