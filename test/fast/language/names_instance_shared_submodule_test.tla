---- MODULE names_instance_shared_submodule_test ----
(* U has the constant from the module that is extended, and H from a submodule
   K of it, where H uses the constant of the enclosing module.  The instance
   replaces the constant there too. *)
EXTENDS NamesConstantInner, TLAPS
---- MODULE U ----
EXTENDS NamesConstantInner, K
G == <<c, H>>
====
I == INSTANCE U WITH c <- 2
THEOREM I!H = <<2>>
  BY DEF I!H
THEOREM I!G = <<2, <<2>>>>
  BY DEF I!G, I!H
====
nostderr: status:failed
