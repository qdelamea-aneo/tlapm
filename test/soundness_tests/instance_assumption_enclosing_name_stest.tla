---- MODULE instance_assumption_enclosing_name_stest ----
(* The assumption A of Inner was dropped because this module defines A. *)
EXTENDS Integers
A == TRUE
---- MODULE Inner ----
EXTENDS ScopeAssume
====
J == INSTANCE Inner WITH c <- 5
THEOREM FALSE
BY J!Negative
====
