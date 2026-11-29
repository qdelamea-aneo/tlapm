---------------------------- MODULE Counter ----------------------------
(***************************************************************************)
(* Abstract specification: an incremental counter.                        *)
(*   x = 0 initially, every step is x' = x + 1, stuttering allowed.       *)
(***************************************************************************)
EXTENDS Naturals, TLAPS

VARIABLE x

Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x

TypeOK == x \in Nat

THEOREM TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_x => TypeOK'
  BY DEF TypeOK, Next
<1>. QED  BY <1>1, <1>2, PTL DEF Spec
==========================================================================
