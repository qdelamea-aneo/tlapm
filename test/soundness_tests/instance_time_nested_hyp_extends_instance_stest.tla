---- MODULE instance_time_nested_hyp_extends_instance_stest ----
(* INSTANCE of a module that extends the constant module.  The theorem
   is false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J == INSTANCE InstTimeExt WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
  BY J!L, PTL
====
