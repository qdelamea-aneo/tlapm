---- MODULE tquant_eeintro_noninjective_stest ----
(* Two bound variables must not be replaced by the same witness variable.
   ~ENABLED (v' # v') is true, but \EE x1, x2 : ~ENABLED (x1' # x2') is
   false for every behavior. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM \EE x1, x2 : ~ ENABLED (x1' # x2')
<1>1. ~ ENABLED (v' # v')  BY ExpandENABLED
<1> QED BY <1>1, EEIntro
====
