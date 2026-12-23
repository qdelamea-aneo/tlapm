---- MODULE tquant_eeintro_eq_side_shadow_stest ----
(* A hypothesis of the fact that mentions its variable must not be taken
   for a side hypothesis.  Here the variable declared by the fact has the
   name of a declared variable, so that its hypothesis [](x = 1) is printed
   like the usable assumption [](x = 1) about the OTHER x.
   The fact <1>1 is valid.  The theorem is false: a behavior in which the
   declared x is always 1 satisfies the assumption, and \EE x : FALSE is
   false. *)
EXTENDS TLAPS
VARIABLE x

THEOREM ASSUME [](x = 1) PROVE \EE z : FALSE
<1>1. ASSUME NEW VARIABLE x, [](x = 0), [](x = 1) PROVE FALSE
  <2>1. x = 0 /\ x = 1 => FALSE  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEIntro
====
sany-rejects: Multiply-defined symbol
