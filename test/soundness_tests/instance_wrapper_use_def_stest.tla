---- MODULE instance_wrapper_use_def_stest ----
(* ENABLED under two levels of INSTANCE; strong fairness; the dummy
   definition is cited by USE DEF.
   The theorem is false: x = TRUE and v = FALSE forever; the flip of x is
   always enabled and never taken. *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE WrapMidT
USE DEF R!EnabledWrapper
THEOREM BadPTL == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => R!I(v)!SFair
<1>1. x = TRUE => x \in BOOLEAN  OBVIOUS
<1>2. [FALSE]_<<x, v>> => [R!I(v)!Flip]_<<x, v>>  BY DEF R!I!Flip
<1> QED BY <1>1, <1>2, PTL DEF R!I!SFair, R!I!Flip
====
sany-rejects: Unknown operator: `R!EnabledWrapper'
