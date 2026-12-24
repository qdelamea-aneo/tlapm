---- MODULE instance_constant_level_name_test ----

\* The level of Q(x) is 1.  In the definition of J!D(b), the parameter a of the
\* instance is in the scope of the bound identifier of LAMBDA a : c, which has
\* the same name.  It still counts for the level of J!D.  The theorem is false
\* for a step that changes x.
---- MODULE M ----
CONSTANT c
THEOREM T == c' = c
OBVIOUS
====

---- MODULE N ----
CONSTANT c
H(P(_)) == P(0)
D == H(LAMBDA a : c)
====

VARIABLE x

J(a) == INSTANCE N WITH c <- a
Q(b) == J(b)!D
I == INSTANCE M WITH c <- Q(x)

THEOREM x' = x
BY I!T DEF Q, J!D, J!H

====
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'c' is 1
sany-rejects: Level error in instantiating module 'M':
