---- MODULE instance_unnamed_redefines_stest ----
(* An unnamed INSTANCE does not change the meaning of a name (SANY warns). *)
EXTENDS TLAPS
---- MODULE N ----
R == TRUE
====
R == FALSE
INSTANCE N
THEOREM R
  BY DEF R
====
