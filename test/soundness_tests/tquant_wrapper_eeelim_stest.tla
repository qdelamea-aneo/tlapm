---- MODULE tquant_wrapper_eeelim_stest ----
(* ENABLED under two levels of INSTANCE, in the fact eliminated by EEElim:
   R!HE is \EE q : ENABLED <<x' = ~x /\ q' = q>>_<<x, q>>, and the rule must
   not take FALSE for its body.
   The theorem is false: when x = TRUE, R!HE is true. *)
EXTENDS TLAPS
VARIABLE x
R == INSTANCE WrapMidT
THEOREM NotEnabled == R!HE => FALSE
<1>1. ASSUME NEW VARIABLE q, FALSE PROVE FALSE  BY <1>1
<1> QED BY <1>1, EEElim
====
