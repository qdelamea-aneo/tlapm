---- MODULE tquant_eeelim_curried_extra_hyp_stest ----
(* A goal A => (E => FALSE) and a fact with a hypothesis that is neither
   A nor a conjunct of the body of E.  The fact <1>1 is valid (y # y is
   false).
   The theorem is false: y = y and \EE x : x = 0 are true for every
   behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM (y = y) => ((\EE x : x = 0) => FALSE)
<1>1. ASSUME NEW VARIABLE x PROVE (y # y) => (x = 0 => FALSE)
  OBVIOUS
<1> QED BY <1>1, EEElim
====
