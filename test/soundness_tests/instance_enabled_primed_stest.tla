---- MODULE instance_enabled_primed_stest ----
(* An instantiated ENABLED under a prime inside ENABLED.  I0!En is equivalent
   to x = 0, so F is ENABLED (x' = 0 /\ x' = 1), that is FALSE.  The outer
   ENABLED must bind the x of I0!En.  Wrong is false in a state with x = 0;
   with the valid ~F it gave x # 0. *)
EXTENDS TLAPS
VARIABLE x
I0 == INSTANCE InstEnA
F == ENABLED ((I0!En)' /\ x' = 1)
THEOREM Wrong == F <=> (x = 0)
BY ExpandENABLED DEF F, I0!En
====
