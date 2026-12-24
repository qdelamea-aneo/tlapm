---- MODULE instance_wrapper_user_operator_stest ----
(* The middle module WrapMidOwn does not extend TLAPS and defines an
   operator of its own named EnabledWrapper (as TRUE).  The ENABLED of
   the module that it instantiates is not that operator: it used to be
   bound to it when WrapMidOwn was instantiated in turn, and DEF then
   replaced ENABLED by TRUE.
   The theorem is false: R!I(v)!FairStuck is WF of an action that is never
   enabled (x' # x /\ x' = x), which is true of every behavior. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidOwn
THEOREM NotFair == ~R!I(v)!FairStuck
<1>1. ~<<R!I(v)!Stuck>>_<<x, v>>  BY DEF R!I!Stuck
<1> QED BY <1>1, PTL DEF R!I!FairStuck, R!EnabledWrapper
====
