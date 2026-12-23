------------------------------- MODULE InnerQ -------------------------------
(* Specifying-Systems style internal module.  No named theorem and no
   EXTENDS TLAPS before the definitions: upstream issue #385.            *)
EXTENDS Naturals
CONSTANT N
VARIABLES out, q
Init == out = 0 /\ q = 0
Step == q < N /\ q' = q + 1 /\ out' = (q + 1) % 2
En   == ENABLED <<Step>>_<<out, q>>   \* needed by clients, see issue69 tests
Spec == Init /\ [][Step]_<<out, q>> /\ WF_<<out, q>>(Step)
=============================================================================
