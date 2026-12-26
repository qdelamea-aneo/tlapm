---- MODULE enabledrules_pragma_name_stest ----
(* The same pragma as ENABLEDrules of TLAPS under another name. *)
EXTENDS TLAPS
VARIABLE x
MyRule == TRUE (*{ by (prover:"enabledrules") }*)

THEOREM L == ASSUME x' = 1 PROVE ENABLED (x' = 0) => ENABLED FALSE
<1>1. (x' = 0) => FALSE
  OBVIOUS
<1> QED BY <1>1, MyRule

LEMMA E == ENABLED (x' = 0) /\ ~ENABLED FALSE
  BY ExpandENABLED

THEOREM Bad == x' = 1 => FALSE
  BY L, E
====
