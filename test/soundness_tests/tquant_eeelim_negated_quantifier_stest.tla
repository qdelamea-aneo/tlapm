---- MODULE tquant_eeelim_negated_quantifier_stest ----
(* The antecedent of the goal is the NEGATION of a formula \EE x : F: it
   is not a formula \EE x : F that could be eliminated.
   The theorem is false: \EE x : x # x is false for every behavior, so
   the antecedent is true. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (~(\EE x : x # x)) => FALSE
<1>1. ASSUME NEW VARIABLE x, x # x PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
