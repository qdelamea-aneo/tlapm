---- MODULE ScopeAssume ----
(* For the instance_assumption_*_stest.tla tests. *)
EXTENDS Integers
CONSTANT c
ASSUME A == c < 0
THEOREM Negative == c < 0
BY A
====
