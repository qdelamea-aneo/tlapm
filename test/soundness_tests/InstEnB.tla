---- MODULE InstEnB ----
(* Used by instance_enabled_primed_nested_stest.  F is
   ENABLED (x' = 0 /\ x' = 1), that is FALSE.  TB is valid and is proved
   without expanding the instantiated ENABLED under the prime. *)
EXTENDS TLAPS
VARIABLE x
I0 == INSTANCE InstEnA
F == ENABLED ((I0!En)' /\ x' = 1)
THEOREM L2 == I0!En <=> (x = 0)
BY ExpandENABLED DEF I0!En
THEOREM TB == ~F
<1>1. ((I0!En)' /\ x' = 1) <=> ((x = 0)' /\ x' = 1)
  BY L2, PTL
<1>2. F <=> ENABLED ((x = 0)' /\ x' = 1)
  BY <1>1, ENABLEDrules DEF F
<1>3. ~ ENABLED ((x = 0)' /\ x' = 1)
  BY ExpandENABLED
<1> QED BY <1>2, <1>3
====
