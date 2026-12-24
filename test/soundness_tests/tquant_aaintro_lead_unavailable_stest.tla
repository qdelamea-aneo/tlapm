---- MODULE tquant_aaintro_lead_unavailable_stest ----
(* The fact <1>1 has the hypothesis FALSE in front of the declaration of
   its variable, and FALSE is not a usable fact.
   The theorem is false: for the behavior in which x is always 1,
   [](x = 0) does not hold, so \AA x : [](x = 0) is false for every
   behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \AA x : [](x = 0)
<1>1. ASSUME FALSE, NEW VARIABLE x PROVE [](x = 0)
  BY <1>1
<1> QED BY <1>1, AAIntro
====
