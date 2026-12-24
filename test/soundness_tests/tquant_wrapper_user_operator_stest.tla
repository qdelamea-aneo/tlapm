---- MODULE tquant_wrapper_user_operator_stest ----
(* The middle module WrapMidOwn does not extend TLAPS and defines an
   operator of its own named EnabledWrapper (as TRUE).  The ENABLED of
   the module that it instantiates is not that operator, and the rule
   EEElim must not unfold it as such.
   The theorem is false: R!HStuck is \EE q : WF_<<x, q>>(x' # x /\ x' = x),
   which is true of every behavior, because the action is never enabled.
   Step <1>1 is valid. *)
EXTENDS TLAPS
VARIABLE x
R == INSTANCE WrapMidOwn
THEOREM NotFair == R!HStuck => FALSE
<1>1. ASSUME NEW VARIABLE q,
             <>[]TRUE => []<><<x' # x /\ x' = x>>_<<x, q>>
      PROVE  FALSE
  <2>1. ~<<x' # x /\ x' = x>>_<<x, q>>  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, EEElim
====
