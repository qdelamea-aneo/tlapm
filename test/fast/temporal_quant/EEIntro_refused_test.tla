---- MODULE EEIntro_refused_test ----
(* Uses of EEIntro that are refused although the theorems are true.  Each
   theorem below has exactly one obligation that must fail. *)
EXTENDS TLAPS
VARIABLES x, y

(* the witness is not a state function *)
THEOREM R1 == \EE h : [](h = h)
<1>1. ASSUME NEW VARIABLE h, [](h = x') PROVE [](h = h)
  OMITTED
<1> QED BY <1>1, EEIntro

(* there is no equation for the variable *)
THEOREM R2 == \EE h : [](h = h)
<1>1. ASSUME NEW VARIABLE h PROVE [](h = h)
  OMITTED
<1> QED BY <1>1, EEIntro

(* the candidate witness is a constant, not a variable *)
THEOREM R3 == ASSUME NEW c, [](c = 0) PROVE \EE h : [](h = 0)
BY EEIntro

(* the fact F(v) is not usable (hidden assumption of the named step) *)
THEOREM R4 == \EE h : [](h = y) => [](h = y)
<1>1. ASSUME [](x = y) PROVE \EE h : [](h = y)
  BY EEIntro
<1> QED OMITTED
====
stderr: 4/[0-9]+ obligations failed
