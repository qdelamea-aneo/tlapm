---- MODULE tquant_eeintro_lead_unavailable_stest ----
(* Second form of EEIntro.  The fact <1>1 has the hypothesis 0 = 1 in
   front of the declaration of its variable, and 0 = 1 is not a usable
   fact.
   The theorem is false: no x is always 0 and always 1. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \EE x : [](x = 0) /\ [](x = 1)
<1>1. ASSUME 0 = 1, NEW VARIABLE x, [](x = 0) PROVE [](x = 0) /\ [](x = 1)
  <2>1. x = 0 => x = 1  BY <1>1
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEIntro
====
