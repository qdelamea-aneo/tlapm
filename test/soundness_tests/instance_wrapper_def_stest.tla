---- MODULE instance_wrapper_def_stest ----
(* ENABLED under two levels of INSTANCE, no \EE rule: WrapFairMidT
   extends TLAPS and contains I == INSTANCE WrapFairInner.  The ENABLED
   of R!I!Fair used to be a reference to the definition R!EnabledWrapper
   (a copy of a dummy definition of the module TLAPS, FALSE), which DEF
   expanded.
   The theorem is false: x = TRUE forever is not weakly fair for the flip
   of x. *)
EXTENDS TLAPS
VARIABLE x
R == INSTANCE WrapFairMidT
THEOREM Bad == R!I!Fair
BY PTL DEF R!I!Fair, R!EnabledWrapper
====
sany-rejects: Unknown operator: `R!EnabledWrapper'
