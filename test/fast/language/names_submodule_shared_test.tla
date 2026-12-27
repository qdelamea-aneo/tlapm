---- MODULE names_submodule_shared_test ----
(* A module that extends NamesSubmodules has its submodules, also if the
   enclosing module has them already. *)
EXTENDS NamesSubmodules, TLAPS
---- MODULE U ----
EXTENDS NamesSubmodules
====
---- MODULE Q ----
EXTENDS NamesSubmoduleToo
---- MODULE W ----
EXTENDS U
I == INSTANCE K
THEOREM I!D = 1
  BY DEF I!D
====
====
---- MODULE V ----
(* the K of L *)
EXTENDS L, K
THEOREM D = 3
  BY DEF D
====
====
nostderr: status:failed
