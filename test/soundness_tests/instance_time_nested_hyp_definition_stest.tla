---- MODULE instance_time_nested_hyp_definition_stest ----
(* Like instance_time_nested_hyp_stest, with a defined state function
   substituted for the constant.  The theorem is false: x = 0 in the
   first state, then x = 1. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
S == x + 1
I == INSTANCE InstTimeD WITH c <- S
THEOREM (S = 1) => <>[](S = 1)
  BY I!L, PTL
====
