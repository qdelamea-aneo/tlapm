---- MODULE names_instance_constant_module_test ----
(* U is a constant module, so a variable can replace its constant, also where
   the submodule K uses it. *)
EXTENDS NamesConstant, TLAPS
---- MODULE K ----
E == <<c, 1>>
====
---- MODULE U ----
EXTENDS NamesConstant, K
====
VARIABLE x
I == INSTANCE U WITH c <- x
THEOREM I!E = <<x, 1>>
  BY DEF I!E
====
nostderr: status:failed
