---- MODULE tquant_time_now_body_implication_stest ----
(* As tquant_time_now_body_stest, with the implication form of the fact:
   the fact <1>1 is false (y = 0 now does not give [](y = 0)) and must not
   be provable; EEElim itself would accept <1>2.
   The theorem is false: take a behavior in which y is 0 only initially. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ASSUME \EE x : (x = y) /\ (y = 0) PROVE [](y = 0)
<1>1. ASSUME NEW VARIABLE x PROVE (x = y) /\ (y = 0) => [](y = 0)
  BY PTL
<1> QED BY <1>1, EEElim
====
