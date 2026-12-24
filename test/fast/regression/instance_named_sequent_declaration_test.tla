---- MODULE instance_named_sequent_declaration_test ----

\* As instance_named_sequent_test, with a declaration in the assumptions.

EXTENDS TLAPS

---- MODULE InnerModule ----
VARIABLE v
THEOREM T == ASSUME NEW CONSTANT c, c = v PROVE v = c
OBVIOUS
P == v
============================

Inner(w) == INSTANCE InnerModule WITH v <- w

THEOREM Inner(TRUE)!P
BY DEF Inner!P

====
