---- MODULE instance_time_nested_hyp_submodule_stest ----
(* The constant module is a submodule.  The theorem is false: x = 1 in
   the first state, then x = 0. *)
EXTENDS TLAPS, Integers
---- MODULE In ----
CONSTANT c
THEOREM L == ASSUME ASSUME c = 1 PROVE FALSE PROVE ~(c = 1)  OBVIOUS
====
VARIABLES x, y
INSTANCE In WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
  BY L, PTL
====
