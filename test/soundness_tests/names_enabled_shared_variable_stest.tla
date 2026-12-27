---- MODULE names_enabled_shared_variable_stest ----
(* U and this module have the same x, so I!F is ENABLED (x' = 1 /\ x' = 2). *)
EXTENDS NamesVariable, TLAPS
A == x' = 1
---- MODULE U ----
EXTENDS NamesVariable, TLAPS
F == ENABLED (A /\ x' = 2)
THEOREM T == ~F
  BY ExpandENABLED DEF F, A
====
I == INSTANCE U
LEMMA I!F
  BY ExpandENABLED DEF I!F, A
THEOREM FALSE
  BY I!F, I!T
====
