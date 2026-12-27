---- MODULE names_variable_again_stest ----
(* A variable that a submodule declares again is the one of the enclosing
   module (SANY warns), so the action is not enabled. *)
EXTENDS TLAPS
VARIABLE x
A == x' = 1
---- MODULE S ----
VARIABLE x
THEOREM ENABLED (A /\ x' = 2)
BY ExpandENABLED DEF A
====
====
