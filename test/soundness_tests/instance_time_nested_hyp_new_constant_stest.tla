---- MODULE instance_time_nested_hyp_new_constant_stest ----
(* The imported theorem declares a constant.  The theorem is false for
   every e: x = e in the first state, then x # e. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeC WITH c <- x, d <- y
THEOREM ASSUME NEW e PROVE (x = e) => <>[](x = e)
  BY I!Par, PTL
====
