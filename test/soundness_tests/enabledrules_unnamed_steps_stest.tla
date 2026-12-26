---- MODULE enabledrules_unnamed_steps_stest ----
EXTENDS TLAPS
VARIABLE x

LEMMA E == ENABLED (x' = 0) /\ ~ENABLED FALSE
  BY ExpandENABLED

THEOREM Bad == x' = 1 => FALSE
<1>1. ASSUME x' = 1 PROVE ENABLED (x' = 0) => ENABLED FALSE
  <2> USE ONLY TRUE
  <2> (x' = 0) => FALSE
    BY <1>1
  <2> TRUE
    OBVIOUS
  <2> QED BY ENABLEDrules
<1>2. QED BY <1>1, E
====
