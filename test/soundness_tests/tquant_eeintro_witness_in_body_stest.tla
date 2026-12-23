---- MODULE tquant_eeintro_witness_in_body_stest ----
(* The witness variable v occurs in the body of the quantifier (no
   definition involved): F[v/x] is ~ENABLED (v' # v'), true, while
   \EE x : ~ENABLED (x' # v') is false for every behavior. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM \EE x : ~ ENABLED (x' # v')
<1>1. ~ ENABLED (v' # v')  BY ExpandENABLED
<1> QED BY <1>1, EEIntro
====
