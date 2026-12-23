---- MODULE tquant_time_now_body_stest ----
(* The body of an eliminated \EE that is not closed under suffixes must
   not be usable as an "always" fact.  The step <1>1 is a correct use of
   EEElim (and is accepted); what must fail is <1>2, where PTL would need
   [](y = 0) from the assumption y = 0 of the new scope.
   The theorem is false: take a behavior in which y is 0 only initially. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ASSUME \EE x : (x = y) /\ (y = 0) PROVE [](y = 0)
<1>1. SUFFICES ASSUME NEW VARIABLE x, (x = y) /\ (y = 0) PROVE [](y = 0)
  BY EEElim
<1>2. [](y = 0)  BY <1>1, PTL
<1> QED BY <1>2
====
