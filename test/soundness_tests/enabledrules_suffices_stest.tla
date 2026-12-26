---- MODULE enabledrules_suffices_stest ----
EXTENDS TLAPS
VARIABLE x

LEMMA E == ENABLED (x' = 0) /\ ~ENABLED FALSE
  BY ExpandENABLED

THEOREM Bad == x' = 1 => FALSE
<1>1. ASSUME x' = 1 PROVE ENABLED (x' = 0) => ENABLED FALSE
  <2> USE ONLY TRUE
  <2>1. (x' = 0) => FALSE
    <3>1. SUFFICES (x' = 0) => FALSE
      OBVIOUS
    <3>2. QED BY <1>1
  <2>2. QED BY <2>1, ENABLEDrules
<1>2. QED BY <1>1, E
====
