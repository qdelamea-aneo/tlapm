---- MODULE tquant_eeintro_freedef_stest ----
(* R1 attack "FreeDef": the witness variable v occurs in the body of the
   quantifier, but only inside the hidden definition of Foo and under
   ENABLED.  Foo(v) is ~ENABLED (v' # v'), which is true.
   The theorem is false: \EE x : ~ENABLED (x' # v') is false for every
   behavior, since x' # v' can always be satisfied. *)
EXTENDS TLAPS
VARIABLES v, w
Foo(a) == ~ ENABLED (a' # v')

THEOREM \EE x : Foo(x)
<1>1. Foo(v)  BY ExpandENABLED DEF Foo
<1> QED BY <1>1, EEIntro
====
