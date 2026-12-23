---- MODULE tquant_eeelim_other_conclusion_stest ----
(* The conclusion of the fact is not the goal.
   The fact <1>1 is trivially valid.
   The theorem is false: \EE x : TRUE is true for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x : TRUE) => FALSE
<1>1. ASSUME NEW VARIABLE x PROVE TRUE
  OBVIOUS
<1> QED BY <1>1, EEElim
====
