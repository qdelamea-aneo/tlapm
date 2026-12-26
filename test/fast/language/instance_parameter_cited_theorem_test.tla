---- MODULE instance_parameter_cited_theorem_test ----
EXTENDS TLAPS, Naturals
---- MODULE K ----
CONSTANT c
ASSUME CA == c = 0
THEOREM CT == c = 0  BY CA
====
(* A theorem of an instance with parameters is cited as a fact.  The module has an
   assumption: tlapm stopped with "Invalid number of arguments". *)
VARIABLE y
J(a) == INSTANCE K WITH c <- a
THEOREM ASSUME y = 0 PROVE y = 0
BY J(y)!CT
====
stderr: All 4 obligations proved
