---- MODULE instance_time_nested_hyp_instance_instance_stest ----
(* INSTANCE, variables for variables, of a module that instantiates the
   constant module for its variable.  The theorem is false: u = 1 in the
   first state, then u = 0. *)
EXTENDS TLAPS, Integers
VARIABLES u, w
J == INSTANCE InstTimeVarMid WITH x <- u, y <- w
THEOREM (u = 1) => <>[](u = 1)
  BY J!I!L, PTL
====
