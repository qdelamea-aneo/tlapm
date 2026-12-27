---- MODULE names_instance_enabled_test ----
(* U, K and this module have the same x and y. *)
EXTENDS NamesVariable, TLAPS
A == x' = 1
---- MODULE K ----
E == ENABLED (x' # x)
====
---- MODULE U ----
EXTENDS NamesVariable, K
F == ENABLED (A /\ x' = 2)
====
I == INSTANCE U
THEOREM ~ I!F
  BY ExpandENABLED DEF I!F, A
(* The instance replaces only the variable that is not primed. *)
J == INSTANCE U WITH x <- 0
THEOREM J!E
  BY ExpandENABLED DEF J!E
THEOREM ~ J!F
  BY ExpandENABLED DEF J!F
====
nostderr: status:failed
