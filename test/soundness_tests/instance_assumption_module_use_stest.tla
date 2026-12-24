---- MODULE instance_assumption_module_use_stest ----

\* The instance of the assumption CA is not a fact, so a USE at module level
\* must not prove it.
\* The theorem is false for y = 0 now and y = 1 at the next state.

EXTENDS TLAPS

---- MODULE K ----
CONSTANT c
ASSUME CA == c = 0
====

VARIABLE y

INSTANCE K WITH c <- y

USE CA

THEOREM y = 0 => [](y = 0)
BY PTL

====
