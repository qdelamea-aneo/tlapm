---- MODULE level_error_temporal_enabled_test ----

\* The argument of this operator cannot be a temporal formula.  This is an
\* error in the module, not a bug in TLAPM.

EXTENDS TLAPS

VARIABLE y

THEOREM ENABLED (\EE x : [](x = y))
OBVIOUS

====
result: 3
stderr: Level error: the argument of .* has level 3
nostderr: Assertion failed
nostderr: a bug in TLAPM
sany-rejects: Level error in applying operator
