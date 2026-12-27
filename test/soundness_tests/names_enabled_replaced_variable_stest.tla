---- MODULE names_enabled_replaced_variable_stest ----
(* E is TRUE, for the module K uses the x of this module, which is the one of
   U.  The instance replaces x, but not the variable x' within ENABLED. *)
EXTENDS NamesVariable, TLAPS
---- MODULE K ----
E == ENABLED (x' # x)
====
---- MODULE U ----
EXTENDS NamesVariable, K
====
I == INSTANCE U WITH x <- 0
THEOREM ~ I!E
  BY ExpandENABLED DEF I!E
====
