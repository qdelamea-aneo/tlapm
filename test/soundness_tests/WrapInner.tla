---- MODULE WrapInner ----
(* Auxiliary module of the tests *wrapper*_stest.tla (ENABLED and \cdot
   under two or more levels of INSTANCE).  It is instantiated by the
   modules WrapMid*.tla. *)
VARIABLES x, q
Flip == x' = ~x /\ q' = q
En == ENABLED <<Flip>>_<<x, q>>
Fair == x \in BOOLEAN /\ q = FALSE /\ [][Flip]_<<x, q>> /\ WF_<<x, q>>(Flip)
SFair == x \in BOOLEAN /\ q = FALSE /\ [][Flip]_<<x, q>> /\ SF_<<x, q>>(Flip)
(* Chg is equivalent to q' # q *)
Idle == x' = x /\ q' = q
Chg == Idle \cdot (q' # q)
(* Stuck is never enabled, so that FairStuck is TRUE *)
Stuck == x' # x /\ x' = x
FairStuck == WF_<<x, q>>(Stuck)
====
