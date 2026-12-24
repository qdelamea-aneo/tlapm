---- MODULE instance_wrapper_def_notlaps_stest ----
(* As instance_wrapper_def_stest, but the middle module does not extend
   TLAPS: the ENABLED of R!I!Fair used to be a reference to the dummy
   definition EnabledWrapper of the module TLAPS extended here.
   The theorem is false: x = TRUE forever. *)
EXTENDS TLAPS
VARIABLE x
R == INSTANCE WrapFairMid
THEOREM Bad == R!I!Fair
BY PTL DEF R!I!Fair, EnabledWrapper
====
sany-rejects: Unknown operator: `EnabledWrapper'
