---- MODULE tquant_wrapper_local_stest ----
(* ENABLED under two levels of INSTANCE, the inner one LOCAL
   (WrapMidLocal), the outer one LOCAL and parametrised: the rule EEElim
   must not take FALSE for the ENABLED in the body of R(x)!HE.
   The theorem is false: when x = TRUE, R(x)!HE is true. *)
EXTENDS TLAPS
VARIABLE x
LOCAL R(a) == INSTANCE WrapMidLocal WITH x <- a
THEOREM NotEnabled == R(x)!HE => FALSE
<1>1. ASSUME NEW VARIABLE q, FALSE PROVE FALSE  BY <1>1
<1> QED BY <1>1, EEElim
====
