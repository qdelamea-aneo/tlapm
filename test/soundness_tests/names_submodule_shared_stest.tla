---- MODULE names_submodule_shared_stest ----
(* W extends U, which has the K of NamesSubmodule1, although this module
   contains it already.  So D is 1. *)
EXTENDS NamesSubmodule1, TLAPS
---- MODULE U ----
EXTENDS NamesSubmodule1
====
---- MODULE Q ----
EXTENDS NamesSubmodule2
---- MODULE W ----
EXTENDS U
I == INSTANCE K
THEOREM I!D = 2
BY DEF I!D
====
====
====
