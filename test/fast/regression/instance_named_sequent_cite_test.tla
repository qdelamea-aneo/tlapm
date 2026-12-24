---- MODULE instance_named_sequent_cite_test ----

\* Theorems with assumptions of a parametrized instance are hidden, and to
\* cite one requires its definition: it is then proved again.

EXTENDS TLAPS

---- MODULE InnerModule ----
EXTENDS TLAPS
VARIABLE v
P(c) == v = c
THEOREM T == ASSUME NEW CONSTANT c, c = v PROVE P(c)
BY DEF P
============================

VARIABLE q

Inner(w) == INSTANCE InnerModule WITH v <- w

THEOREM ASSUME NEW CONSTANT d, d = q PROVE Inner(q)!P(d)
BY Inner(q)!T DEF Inner!T, Inner!P

====
