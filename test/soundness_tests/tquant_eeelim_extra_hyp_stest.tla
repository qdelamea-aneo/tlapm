---- MODULE tquant_eeelim_extra_hyp_stest ----
(* The fact has a hypothesis about x that is not a conjunct of the body of
   the quantified formula.  The fact <1>1 is valid.
   The theorem is false: \EE x : x = 0 is true for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x : x = 0) => FALSE
<1>1. ASSUME NEW VARIABLE x, x = 0, x = 1 PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
