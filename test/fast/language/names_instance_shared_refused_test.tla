---- MODULE names_instance_shared_refused_test ----
(* U and this module extend NamesConstant.  The instance replaces the constant
   in G, but the F of this module depends on it too. *)
EXTENDS NamesConstant, TLAPS
F == <<c, c>>
---- MODULE U ----
EXTENDS NamesConstant
G == <<c, F>>
====
I == INSTANCE U WITH c <- 5
THEOREM I!P = <<5>>
  BY DEF I!P
====
result: 3
stderr: in common with the module that contains it
nostderr: status:proved
