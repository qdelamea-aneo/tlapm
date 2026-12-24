---- MODULE instance_time_nested_hyp_extends_stest ----
(* EXTENDS of a module that instantiates the constant module for its
   variable x.  The theorem is false: x = 1 in the first state, then
   x = 0. *)
EXTENDS InstTimeVarMid, TLAPS, Integers
THEOREM (x = 1) => <>[](x = 1)
  BY I!L, PTL
====
