---- MODULE tquant_eeelim_lead_partial_stest ----
(* The hypothesis in front of the variable of the fact <1>2 is a
   conjunction, one conjunct of which (y = y) is a usable fact and the
   other one (y # y) is not.  <1>2 is valid because of the latter.
   The theorem is false: \EE x : x = 0 is true for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x : x = 0) => FALSE
<1>1. y = y  OBVIOUS
<1>2. ASSUME y = y /\ y # y, NEW VARIABLE x, x = 0 PROVE FALSE
  BY <1>2
<1> QED BY <1>1, <1>2, EEElim
====
