---- MODULE instance_time_nested_hyp_two_levels_own_stest ----
(* Like instance_time_nested_hyp_two_levels_stest, with the theorem of
   the middle module.  The theorem is false: x = 1 in the first state,
   then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J == INSTANCE InstTimeMid WITH e <- x
THEOREM (x = 1) => <>[](x = 1)
  BY J!ML, PTL
====
