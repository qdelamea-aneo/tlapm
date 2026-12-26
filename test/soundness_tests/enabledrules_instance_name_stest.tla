---- MODULE enabledrules_instance_name_stest ----
EXTENDS Naturals
VARIABLE x
T == INSTANCE TLAPS

THEOREM L == ASSUME x' = 1 PROVE ENABLED (x' = 0) => ENABLED FALSE
<1>1. (x' = 0) => FALSE
  OBVIOUS
<1> QED BY <1>1, T!ENABLEDrules

LEMMA E == ENABLED (x' = 0) /\ ~ENABLED FALSE
  BY T!ExpandENABLED

THEOREM Bad == x' = 1 => FALSE
  BY L, E
====
