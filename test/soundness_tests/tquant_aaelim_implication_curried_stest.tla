---- MODULE tquant_aaelim_implication_curried_stest ----
(* Like tquant_aaelim_implication_partial_stest, with the antecedents of
   the fact one after the other: B1 => (B2 => \AA x : F) with only B1
   available.  The theorem is false: v = 0 always and y = 1 always. *)
EXTENDS TLAPS
VARIABLES y, v

LEMMA L == [](v = 0) => ([](y = 0) => \AA x : [](y = 0 /\ x = x))
<1>1. ASSUME NEW VARIABLE x PROVE [](y = 0) => [](y = 0 /\ x = x)
  <2>1. y = 0 => y = 0 /\ x = x  OBVIOUS
  <2> QED BY <2>1, PTL
<1>2. \AA x : [](y = 0) => [](y = 0 /\ x = x)  BY <1>1, AAIntro
<1>3. [](y = 0) => \AA x : [](y = 0 /\ x = x)
  <2>1. ASSUME NEW VARIABLE x PROVE [](y = 0) => [](y = 0 /\ x = x)
    BY <1>1
  <2> QED BY <2>1, AAIntro
<1> QED BY <1>3

THEOREM [](v = 0) => [](y = 0 /\ v = v)
BY L, AAElim
====
