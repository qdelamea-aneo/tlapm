---- MODULE instance_level_accepted_test ----

\* Substitutions that respect the levels.
---- MODULE M ----
CONSTANT c, P(_)
VARIABLE v
A == v' = c /\ P(v)
THEOREM T == c' = c
OBVIOUS
====

CONSTANT k, S
VARIABLE x

Zero(a) == 0
Q(a) == a = k

I == INSTANCE M WITH c <- k, P <- Q, v <- <<x, k>>
J == INSTANCE M WITH c <- Zero(x), P <- LAMBDA a : a \in S, v <- [f \in S |-> x]
\* The parameters of an instance are constants.
K(c) == INSTANCE M WITH P <- Q, v <- k

THEOREM k' = k
BY I!T

\* The constants of a constant module can be replaced by any expression.
---- MODULE N ----
CONSTANT c, R(_)
THEOREM T == R(c) => \E d : R(d)
OBVIOUS
====

N1 == INSTANCE N WITH c <- x', R <- LAMBDA a : a = x

THEOREM x' = x => \E d : d = x
BY N1!T

====
