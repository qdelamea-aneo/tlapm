---- MODULE instance_nested_level_test ----

\* N instantiates the nonconstant module M, so N is not a constant module.
---- MODULE M ----
CONSTANT c
LOCAL D == c'
E == D
====

---- MODULE N ----
CONSTANT e
I == INSTANCE M WITH c <- e
====

VARIABLE e

INSTANCE N

====
result: 3
stderr: Level error in instantiating module 'N': .* substituted for 'e' is 1
sany-rejects: Level error in instantiating module 'N':
