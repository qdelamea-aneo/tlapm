---- MODULE tquant_eeelim_unusable_premise_stest ----
(* The existential formula is only available under a condition that is
   not known: FALSE => \EE x : FALSE is a tautology.
   The theorem FALSE is false. *)
EXTENDS TLAPS
VARIABLE y

THEOREM FALSE
<1>1. FALSE => \EE x : FALSE  BY PTL
<1>2. ASSUME NEW VARIABLE x, FALSE PROVE FALSE
  BY <1>2
<1> QED BY <1>1, <1>2, EEElim
====
