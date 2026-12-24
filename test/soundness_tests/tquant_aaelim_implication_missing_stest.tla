---- MODULE tquant_aaelim_implication_missing_stest ----
(* AAElim must not use the fact B => \AA x : F when B is not available.
   The lemma is valid.  The theorem is false: nothing is known of y. *)
EXTENDS TLAPS
VARIABLES y, v

LEMMA L == [](y = 0) => \AA x : [](y = 0 /\ x = x)
<1>1. ASSUME NEW VARIABLE x PROVE [](y = 0) => [](y = 0 /\ x = x)
  <2>1. y = 0 => y = 0 /\ x = x  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, AAIntro

THEOREM [](y = 0 /\ v = v)
BY L, AAElim
====
