---- MODULE tquant_eeelim_lead_unavailable_stest ----
(* The fact <1>1 has a hypothesis in front of the declaration of its
   variable.  It is valid because that hypothesis is contradictory.  The
   hypothesis is not a usable fact, so EEElim must not use <1>1 (a checker
   that skipped the leading hypothesis would).
   The theorem is false: \EE x : x = 0 is true for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x : x = 0) => FALSE
<1>1. ASSUME y # y, NEW VARIABLE x, x = 0 PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
