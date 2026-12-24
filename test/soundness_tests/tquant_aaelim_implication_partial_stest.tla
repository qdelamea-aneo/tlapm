---- MODULE tquant_aaelim_implication_partial_stest ----
(* AAElim must not use the fact B1 /\ B2 => \AA x : F when only B2 is
   available.  The lemma is valid.  The theorem is false: v = 0 always
   and y = 1 always. *)
EXTENDS TLAPS
VARIABLES y, v

LEMMA L == [](y = 0) /\ [](v = 0) => \AA x : [](y = 0 /\ x = x)
<1>1. ASSUME NEW VARIABLE x PROVE [](y = 0) /\ [](v = 0) => [](y = 0 /\ x = x)
  <2>1. y = 0 => y = 0 /\ x = x  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, AAIntro

THEOREM [](v = 0) => [](y = 0 /\ v = v)
BY L, AAElim
====
