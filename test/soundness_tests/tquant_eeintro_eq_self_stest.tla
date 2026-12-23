---- MODULE tquant_eeintro_eq_self_stest ----
(* The "witness" t of [](x = t) mentions x: no such x need exist.
   The fact <1>1 is valid (its hypothesis is contradictory).
   The theorem \EE x : FALSE is false for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \EE x : FALSE
<1>1. ASSUME NEW VARIABLE x, [](x = (IF x = 0 THEN 1 ELSE 0)) PROVE FALSE
  <2>1. x = (IF x = 0 THEN 1 ELSE 0) => FALSE  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEIntro
====
