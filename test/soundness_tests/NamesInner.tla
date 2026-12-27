---- MODULE NamesInner ----
(* For names_submodule_of_file_stest.  All theorems are true: D is 2 in U,
   and in T, which extends U; the LOCAL definition between them is another
   one. *)
EXTENDS TLAPS
---- MODULE U ----
INSTANCE NamesTwo
THEOREM T2 == D = 2
BY DEF D
====
LOCAL D == 1
---- MODULE T ----
EXTENDS U
THEOREM T3 == D = 2
BY DEF D
====
====
