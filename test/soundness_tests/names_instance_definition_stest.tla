---- MODULE names_instance_definition_stest ----
(* The instance replaces c in the definition of D too: I!E = <<5>>. *)
EXTENDS NamesConstant0, TLAPS
D == <<c>>
---- MODULE U ----
EXTENDS NamesConstant0
E == D
====
I == INSTANCE U WITH c <- 5
THEOREM I!E = <<c>>
  BY DEF I!E, D
====
