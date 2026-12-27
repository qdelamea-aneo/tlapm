---- MODULE names_instance_first_stest ----
(* The D of U is the one of NamesTwo, which U extends first.  (SANY gives the
   names of the two modules in alphabetical order.) *)
EXTENDS NamesOne, TLAPS
---- MODULE U ----
EXTENDS NamesTwo, NamesOne
====
J == INSTANCE U
THEOREM J!D = 1
BY DEF J!D
====
