---- MODULE names_submodule_theorem_stest ----
(* In U and in W, which extends it, T is the name of the theorem of
   NamesTheorem, and not the LOCAL definition that is written between them. *)
EXTENDS NamesLocal, TLAPS
---- MODULE U ----
INSTANCE NamesTheorem
THEOREM T2 == T
BY T
====
LOCAL T == 1 = 2
---- MODULE W ----
EXTENDS U
THEOREM 1 = 2
BY T2 DEF T, T2
====
====
