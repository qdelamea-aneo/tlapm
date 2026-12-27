---- MODULE names_module_of_file_stest ----
(* S1 instantiates the file NamesModule, where V is 1, also in S2, which
   extends S1 after the submodule with this name. *)
EXTENDS TLAPS
---- MODULE S1 ----
I == INSTANCE NamesModule
W == I!V
====
---- MODULE NamesModule ----
V == 2
====
---- MODULE S2 ----
EXTENDS S1
THEOREM W = 2
BY DEF W, I!V
====
====
sany-rejects: Multiply-defined module
