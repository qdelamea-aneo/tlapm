---- MODULE names_submodule_order_test ----
(* D stands for the one of the module that is extended first: 1 in this module,
   2 in U, and so for the modules that extend or instantiate U. *)
EXTENDS NamesOne, NamesTwo, TLAPS
THEOREM D = 1
  BY DEF D
---- MODULE U ----
EXTENDS NamesTwo, NamesOne
THEOREM D = 2
  BY DEF D
====
---- MODULE V ----
EXTENDS U
THEOREM D = 2
  BY DEF D
====
I == INSTANCE U
THEOREM I!D = 2
  BY DEF I!D
====
nostderr: status:failed
