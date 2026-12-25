---- MODULE instance_enabled_primed_small_stest ----
(* I0!En is equivalent to x = 0, so ENABLED ((I0!En)') is ENABLED (x' = 0),
   that is TRUE.  Wrong is false in a state with x = 1. *)
EXTENDS TLAPS
VARIABLE x
I0 == INSTANCE InstEnA
THEOREM Wrong == ENABLED ((I0!En)') <=> (x = 0)
BY ExpandENABLED DEF I0!En
====
