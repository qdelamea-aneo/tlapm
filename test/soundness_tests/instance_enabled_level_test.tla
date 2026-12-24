---- MODULE instance_enabled_level_test ----

\* The instance I!D of the ENABLED formula M!D is a state predicate, even though e
\* is a constant, so N is not a constant module.  N!T holds because e' = e.
\* The last theorem is false: a step can change x.
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
D == ENABLED (c' # c)
====

---- MODULE N ----
EXTENDS TLAPS
CONSTANT e
I == INSTANCE M WITH c <- e
THEOREM T == ~I!D
BY ExpandENABLED DEF I!D
====

VARIABLE x

J == INSTANCE N WITH e <- x

THEOREM ~J!I!D
BY J!T

====
result: 3
stderr: Level error in instantiating module 'N': .* substituted for 'e' is 1
sany-rejects: Level error in instantiating module 'N':
