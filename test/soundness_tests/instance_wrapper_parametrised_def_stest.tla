---- MODULE instance_wrapper_parametrised_def_stest ----
(* ENABLED under two levels of INSTANCE, both parametrised; DEF of the
   dummy definition.
   The theorem is false: R(x)!I(v)!En is true when x = TRUE. *)
EXTENDS TLAPS
VARIABLES x, v
R(a) == INSTANCE WrapMidT WITH x <- a
THEOREM NotEn == ~R(x)!I(v)!En
BY DEF R!I!En, R!EnabledWrapper
====
sany-rejects: Unknown operator: `R!EnabledWrapper'
