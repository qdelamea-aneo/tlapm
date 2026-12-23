---- MODULE tquant_eeintro_eq_not_equation_stest ----
(* The hypothesis about x is not an equation [](x = t): nothing shows that
   an x satisfying it exists.  The fact <1>1 is valid.
   The theorem \EE x : FALSE is false for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \EE x : FALSE
<1>1. ASSUME NEW VARIABLE x, [](x # x) PROVE FALSE
  <2>1. x # x => FALSE  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEIntro
====
