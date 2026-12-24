---- MODULE tquant_aaintro_negated_other_hyp_stest ----
(* The goal is \AA x : ~F and the fact proves ~(F /\ K): the hypothesis K
   of the fact is not an antecedent of the body of the goal.  The fact
   <1>1 is valid (no x is always 0 and always 1).
   The theorem is false: for the behavior in which x is always 0,
   [](x = 0) holds. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \AA x : ~[](x = 0)
<1>1. ASSUME NEW VARIABLE x PROVE ~([](x = 0) /\ [](x = 1))
  <2>1. ~(x = 0 /\ x = 1)  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, AAIntro
====
