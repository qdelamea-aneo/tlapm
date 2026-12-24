---- MODULE tquant_eeelim_implication_antecedent_stest ----
(* The antecedent of the goal is an implication (\EE x : F) => FALSE.
   Only the right-hand side of an implication is split: the formula
   \EE x : F is not an antecedent of the goal here.
   The theorem is false: \EE x : x # x is false for every behavior, so
   the antecedent (\EE x : x # x) => FALSE is true. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ((\EE x : x # x) => FALSE) => FALSE
<1>1. ASSUME NEW VARIABLE x, x # x PROVE FALSE
  BY <1>1
<1> QED BY <1>1, EEElim
====
