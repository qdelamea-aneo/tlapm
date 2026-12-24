---- MODULE instance_wrapper_local_def_stest ----
(* ENABLED under two levels of INSTANCE, the outer one LOCAL; DEF of the
   dummy definition.
   The theorem is false: R!I(v)!En is true when x = TRUE. *)
EXTENDS TLAPS
VARIABLES x, v
LOCAL R == INSTANCE WrapMidT
THEOREM NotEn == ~R!I(v)!En
BY DEF R!I!En, R!EnabledWrapper
====
sany-rejects: Unknown operator: `R!EnabledWrapper'
