---- MODULE enabledrewrites_case_action_guard_stest ----
(* See https://github.com/tlaplus/tlapm/issues/389
   A guard of the CASE is an action, so ENABLED cannot be distributed over the
   arms.  ENABLED was dropped.  The left-hand side is TRUE, and the right-hand
   side is x' = 1. *)
EXTENDS TLAPS
VARIABLE x
THEOREM ENABLED (CASE x' = 1 -> TRUE [] OTHER -> FALSE) <=> (CASE x' = 1 -> TRUE [] OTHER -> FALSE)
  BY ENABLEDrewrites
====
