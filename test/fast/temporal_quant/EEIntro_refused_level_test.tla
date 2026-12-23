---- MODULE EEIntro_refused_level_test ----
(* EEIntro: the witness of the state-function form is not a state
   function.  (SANY rejects the module.) *)
EXTENDS TLAPS
VARIABLES x, y

THEOREM \EE h : [](h = h)
<1>1. ASSUME NEW VARIABLE h, [](h = x') PROVE [](h = h)
  OMITTED
<1> QED BY <1>1, EEIntro
====
parser: tlapm
stderr: must be a state function
stderr: 1/[0-9]+ obligations failed
