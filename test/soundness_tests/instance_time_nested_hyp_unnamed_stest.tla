---- MODULE instance_time_nested_hyp_unnamed_stest ----
(* Like instance_time_nested_hyp_stest, with an INSTANCE that has no
   name.  The theorem is false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
INSTANCE InstTimeD WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
  BY L, PTL
====
