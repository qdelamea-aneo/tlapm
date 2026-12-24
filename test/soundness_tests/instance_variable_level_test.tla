---- MODULE instance_variable_level_test ----

\* A variable can be replaced by a state function, not by an action.
---- MODULE M ----
VARIABLE v
THEOREM T == v = v
OBVIOUS
====

VARIABLE x

I == INSTANCE M WITH v <- x'

====
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'v' is 2
sany-rejects: Level error in instantiating module 'M':
