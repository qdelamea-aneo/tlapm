---- MODULE tquant_eeintro_eq_other_conclusion_stest ----
(* The conclusion of the fact is not the body of the goal.
   The fact <1>1 is trivially valid.
   The theorem \EE x : FALSE is false for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \EE x : FALSE
<1>1. ASSUME NEW VARIABLE x, [](x = 0) PROVE TRUE
  OBVIOUS
<1> QED BY <1>1, EEIntro
====
