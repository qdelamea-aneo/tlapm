---- MODULE instance_wrapper_user_operator_top_stest ----
(* This module defines an operator of its own named EnabledWrapper (as
   TRUE) before it instantiates WrapMid, which does not extend TLAPS and
   instantiates WrapInner.  The ENABLED of WrapInner is not that operator.
   The theorem is false: R!I(v)!FairStuck is WF of an action that is never
   enabled, which is true of every behavior. *)
EXTENDS TLAPS
VARIABLES x, v
EnabledWrapper(Op(_)) == TRUE
R == INSTANCE WrapMid
THEOREM NotFair == ~R!I(v)!FairStuck
<1>1. ~<<R!I(v)!Stuck>>_<<x, v>>  BY DEF R!I!Stuck
<1> QED BY <1>1, PTL DEF R!I!FairStuck, EnabledWrapper
====
