---- MODULE names_submodule_instance_extended_stest ----
(* W extends V, where I is an instance of U, so that I!D is the D of NamesOne.
   The I of this module is another instance. *)
EXTENDS NamesOne, TLAPS
---- MODULE U ----
EXTENDS NamesOne
G == 3
====
---- MODULE V ----
I == INSTANCE U
====
I == INSTANCE NamesTwo
---- MODULE W ----
EXTENDS V
THEOREM I!D = 2
BY DEF I!D
====
====
