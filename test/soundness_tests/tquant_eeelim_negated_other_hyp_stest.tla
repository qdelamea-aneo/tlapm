---- MODULE tquant_eeelim_negated_other_hyp_stest ----
(* The goal ~(E /\ P) and the fact ASSUME NEW VARIABLE x PROVE ~(F /\ Q):
   both are negations, but the fact has the hypothesis Q where the goal
   has the antecedent P.  The fact <1>1 is valid (y # y is false).
   The theorem is false: \EE x : x = 0 and y = y are true for every
   behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ~((\EE x : x = 0) /\ y = y)
<1>1. ASSUME NEW VARIABLE x PROVE ~(x = 0 /\ y # y)
  OBVIOUS
<1> QED BY <1>1, EEElim
====
