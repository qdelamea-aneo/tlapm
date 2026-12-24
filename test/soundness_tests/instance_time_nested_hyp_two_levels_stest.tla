---- MODULE instance_time_nested_hyp_two_levels_stest ----
(* Two levels of INSTANCE: InstTimeMid is a constant module that
   instantiates InstTimeD for its constant e.  The theorem is false:
   x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J == INSTANCE InstTimeMid WITH e <- x
THEOREM (x = 1) => <>[](x = 1)
  BY J!I!L, PTL
====
