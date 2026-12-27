---- MODULE names_instance_shared_submodule_stest ----
(* T has been proved in a submodule K, from the assumption of the module that
   contains K, which does not hold for the constant of the instance. *)
EXTENDS NamesConstantInner, TLAPS
---- MODULE U ----
EXTENDS NamesConstantInner, K
====
J == INSTANCE U WITH c <- 2
THEOREM 2 = 1
BY J!T
====
