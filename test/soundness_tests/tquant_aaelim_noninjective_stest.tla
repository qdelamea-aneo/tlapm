---- MODULE tquant_aaelim_noninjective_stest ----
(* \AA x1, x2 : ENABLED (x1' # x2') is true (theorem G and AAIntro), but
   the two bound variables must not be instantiated with the same
   variable.
   The theorem is false: ENABLED (v' # v') is false for every behavior. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM G == ASSUME NEW VARIABLE x1, NEW VARIABLE x2 PROVE ENABLED (x1' # x2')
BY ExpandENABLED

THEOREM ENABLED (v' # v')
<1>1. \AA x1, x2 : ENABLED (x1' # x2')  BY G, AAIntro
<1> QED BY <1>1, AAElim
====
