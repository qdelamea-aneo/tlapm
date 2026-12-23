---- MODULE tquant_eeelim_other_body_stest ----
(* The hypothesis of the fact is not the body of the quantified formula.
   The fact <1>1 is valid.
   The theorem is false: \EE x : TRUE is true for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x : TRUE) => FALSE
<1>1. ASSUME NEW VARIABLE x, FALSE PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
