---- MODULE names_instance_of_submodule_test ----
(* An instance of a submodule defines the names of a module that the
   submodule extends, also if the enclosing module extends it too. *)
EXTENDS NamesOne, TLAPS
---- MODULE Empty ----
EXTENDS NamesOne
====
---- MODULE U ----
EXTENDS TLAPS, NamesOne
G == 3
====
---- MODULE V ----
I == INSTANCE U
H == I!D
INSTANCE U
====
---- MODULE W ----
EXTENDS V
THEOREM I!D = 1 /\ H = 1 /\ G = 3
  BY DEF I!D, H, G
====
E == INSTANCE Empty
I == INSTANCE U
J(x) == INSTANCE U
K == INSTANCE V
THEOREM E!D = 1 /\ I!D = 1 /\ J(5)!D = 1 /\ I!G = 3
  BY DEF E!D, I!D, J!D, I!G
THEOREM K!I!D = 1 /\ K!H = 1
  BY DEF K!I!D, K!H
====
nostderr: status:failed
