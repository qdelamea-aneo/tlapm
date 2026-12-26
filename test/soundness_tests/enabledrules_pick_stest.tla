---- MODULE enabledrules_pick_stest ----
(* The property of a constant introduced by PICK is an assumption about the
   current step. *)
EXTENDS TLAPS
VARIABLE x

LEMMA E == ENABLED (x' = 0) /\ ~ENABLED FALSE
  BY ExpandENABLED

THEOREM x' = 1 => FALSE
<1>1. ASSUME x' = 1 PROVE ENABLED (x' = 0) => ENABLED FALSE
  <2>1. PICK c : c = x' /\ c = 1
    BY <1>1
  <2> USE ONLY TRUE
  <2>2. (x' = 0) => FALSE
    <3> QED BY <2>1
  <2> QED BY <2>2, ENABLEDrules
<1>2. QED BY <1>1, E
====
