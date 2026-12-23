---- MODULE tquant_eeintro_eq_unboxed_stest ----
(* Besides the equation [](x = 1) the fact has the hypothesis x = 0, an
   equation that is not boxed and mentions x: it is neither the definition
   of the witness nor a side hypothesis.  The fact <1>1 is valid.
   The theorem \EE x : FALSE is false for every behavior. *)
EXTENDS TLAPS
VARIABLE y

THEOREM \EE x : FALSE
<1>1. ASSUME NEW VARIABLE x, x = 0, [](x = 1) PROVE FALSE
  <2>1. x = 0 /\ x = 1 => FALSE  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEIntro
====
