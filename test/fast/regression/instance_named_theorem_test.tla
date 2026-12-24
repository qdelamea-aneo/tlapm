---- MODULE instance_named_theorem_test ----

\* Parametrized instances of a module with named theorems, assumptions and
\* unnamed theorems before its definitions
\* (https://github.com/tlaplus/tlapm/issues/385).

EXTENDS TLAPS, Integers

---- MODULE InnerModule ----
VARIABLES q, y

D == y
THEOREM Named == q = q
OBVIOUS
THEOREM TRUE
OBVIOUS

IsZero(a) == a = 0
AXIOM Ax == 0 = 0
P == IsZero(q)
THEOREM Named2 == TRUE
OBVIOUS
Spec == [](q = y /\ P)
R == D = q
============================

VARIABLE y

Inner(q) == INSTANCE InnerModule
Two(q, z) == INSTANCE InnerModule WITH y <- z

Spec == \EE q : Inner(q)!Spec

THEOREM Inner(y)!P <=> y = 0
BY DEF Inner!P, Inner!IsZero

THEOREM ASSUME NEW VARIABLE x PROVE Inner(x)!R <=> y = x
BY DEF Inner!R, Inner!D

THEOREM Two(1, 2)!P <=> 1 = 0
BY DEF Two!P, Two!IsZero

THEOREM ASSUME NEW VARIABLE x PROVE Two(x, 2)!R <=> 2 = x
BY DEF Two!R, Two!D

THEOREM ASSUME NEW VARIABLE x PROVE Inner(x)!Spec <=> [](x = y /\ x = 0)
BY PTL DEF Inner!Spec, Inner!P, Inner!IsZero

THEOREM Spec <=> \EE q : [](q = y /\ q = 0)
BY PTL DEF Spec, Inner!Spec, Inner!P, Inner!IsZero

====
