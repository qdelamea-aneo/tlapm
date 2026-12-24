---- MODULE instance_wrapper_expandenabled_def_stest ----
(* ENABLED under two levels of INSTANCE; ExpandENABLED and DEF of the
   dummy definition in the same BY.
   The theorem is false: R!I(v)!En is ENABLED <<x' = ~x /\ v' = v>>_<<x, v>>,
   which is true when x = TRUE. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
THEOREM NotEn == ~R!I(v)!En
BY ExpandENABLED DEF R!I!En, R!EnabledWrapper, R!I!Flip
====
sany-rejects: Unknown operator: `R!EnabledWrapper'
