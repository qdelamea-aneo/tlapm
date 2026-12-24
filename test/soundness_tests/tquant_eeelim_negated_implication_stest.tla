---- MODULE tquant_eeelim_negated_implication_stest ----
(* The goal ~(E => FALSE) is equivalent to E, a formula \EE x : F.  It is
   read as (E => FALSE) => FALSE: E is not an antecedent of the goal.
   The theorem is false: \EE x : x # x is false for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ~((\EE x : x # x) => FALSE)
<1>1. ASSUME NEW VARIABLE x, x # x PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
