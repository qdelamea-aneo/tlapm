---- MODULE instance_enabled_cdot_second_stest ----
(* An instantiated ENABLED in the second argument of \cdot, where it is
   evaluated in the intermediate state.  I0!En is equivalent to x = 0, so the
   left-hand side is x' = 0.  Wrong is false for a step from x = 1 to x = 0. *)
EXTENDS TLAPS
VARIABLE x
I0 == INSTANCE InstEnA
THEOREM Wrong == ((x' = 0) \cdot (I0!En /\ x' = x)) <=> (x' = 0 /\ x = 0)
BY ExpandENABLED, ExpandCdot DEF I0!En
====
