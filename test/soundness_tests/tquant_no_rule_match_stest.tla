---- MODULE tquant_no_rule_match_stest ----
(* A rule pragma decides the obligation alone, and an obligation that the
   rule does not match fails.  Here the fact <1>1 has the hypothesis
   [](x = y), which is not part of the body of the quantified formula.
   The fact <1>1 is valid and proved.
   The theorem is false: take a behavior in which y is always 1. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (\EE x : [](x = 0)) => [](y = 0)
<1>1. ASSUME NEW VARIABLE x, [](x = 0), [](x = y) PROVE [](y = 0)
  <2>1. x = 0 /\ x = y => y = 0  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEElim
====
