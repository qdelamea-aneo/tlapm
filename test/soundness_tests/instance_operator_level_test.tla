---- MODULE instance_operator_level_test ----

\* The constant operator P of M is replaced by an operator that depends on the
\* variable x.  M!T holds because P(0) is a constant.  The last theorem is false
\* for x = 0 now and x = 1 at the next state.
EXTENDS TLAPS

---- MODULE M ----
CONSTANT P(_)
THEOREM T == P(0) => P(0)'
OBVIOUS
====

VARIABLE x

I == INSTANCE M WITH P <- LAMBDA a : x = a

THEOREM x = 0 => x' = 0
BY I!T

====
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'P' is 1
sany-rejects: Level error in instantiating module 'M':
