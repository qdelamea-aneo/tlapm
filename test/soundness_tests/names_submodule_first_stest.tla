---- MODULE names_submodule_first_stest ----
(* K is the submodule of L, which is extended first.  So D is 3.  (SANY gives
   the names of the two modules in alphabetical order.) *)
EXTENDS NamesSubmodule1, TLAPS
---- MODULE V ----
EXTENDS L, K
THEOREM D = 1
BY DEF D
====
====
