---- MODULE tquant_eeelim_curried_fact_premise_stest ----
(* The usable fact <1>1 is B1 => (B2 => \EE x : F).  It gives \EE x : F
   only if B1 AND B2 are usable facts; here y = 2 is not.  <1>1 is valid
   (y cannot be 1 and 2), and so is <1>2.
   The theorem is false: any behavior with y = 1 in its first state. *)
EXTENDS TLAPS, Naturals
VARIABLE y

THEOREM ASSUME y = 1 PROVE FALSE
<1>1. (y = 1) => ((y = 2) => \EE x : x # x)
  OBVIOUS
<1>2. ASSUME NEW VARIABLE x, x # x PROVE FALSE
  BY <1>2
<1> QED BY <1>1, <1>2, EEElim
====
