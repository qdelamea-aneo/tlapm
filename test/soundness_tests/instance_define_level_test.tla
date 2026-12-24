---- MODULE instance_define_level_test ----

\* The check also applies to an INSTANCE in a proof.
---- MODULE M ----
CONSTANT c
D == c'
====

\* SANY rejects the DEFINE below without this instance of M:
\* https://github.com/tlaplus/tlaplus/issues/473
M0 == INSTANCE M WITH c <- 0

THEOREM ASSUME NEW STATE s PROVE TRUE
<1> DEFINE I == INSTANCE M WITH c <- s
<1> QED
  OBVIOUS

====
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'c' is 1
sany-rejects: Level error in instantiating module 'M':
