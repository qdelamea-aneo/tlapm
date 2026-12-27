---- MODULE names_instance_shared_operator_test ----
(* The instance K replaces the x that the enclosing module has too.  The
   definition before the submodule has two parameters. *)
EXTENDS NamesVariable, TLAPS
Pair(u, v) == <<u, v>>
---- MODULE U ----
EXTENDS NamesVariable
E == Pair(x, 3)
====
K == INSTANCE U WITH x <- y
THEOREM K!E = <<y, 3>>
  BY DEF K!E, Pair
====
nostderr: status:failed
