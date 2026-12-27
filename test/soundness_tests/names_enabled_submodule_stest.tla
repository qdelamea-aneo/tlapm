---- MODULE names_enabled_submodule_stest ----
(* I!F means the same in U and in V. *)
EXTENDS NamesVariable, TLAPS
A == x' = 1
---- MODULE U ----
EXTENDS NamesVariable, TLAPS
---- MODULE K ----
F == ENABLED (A /\ x' = 2)
====
I == INSTANCE K
THEOREM T == ~ I!F
  BY ExpandENABLED DEF I!F, A
====
---- MODULE V ----
EXTENDS U, TLAPS
THEOREM FALSE
<1>1. I!F
  BY ExpandENABLED DEF I!F, A
<1>2. QED
  BY <1>1, T
====
====
