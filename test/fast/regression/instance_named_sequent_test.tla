---- MODULE instance_named_sequent_test ----

\* Parametrized instances of a module that has a named theorem with
\* assumptions, whose definition in the instance is a sequent.

EXTENDS TLAPS

---- MODULE InnerModule ----
VARIABLE v
THEOREM T == ASSUME v = 1 PROVE v = 1
OBVIOUS
Spec == [](v = 1)
============================

Inner(w) == INSTANCE InnerModule WITH v <- w

Spec == \EE q : Inner(q)!Spec

THEOREM 1 = 1
OBVIOUS

THEOREM \A x : x = x
BY Zenon

====
