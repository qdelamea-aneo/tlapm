---- MODULE instance_wrapper_three_levels_def_stest ----
(* ENABLED under three levels of INSTANCE (WrapOuterT, WrapMidT,
   WrapInner); DEF of the dummy definition.
   The theorem is false: x = TRUE and v = FALSE forever. *)
EXTENDS TLAPS
VARIABLES x, v
T == INSTANCE WrapOuterT
THEOREM BadPTL == (x = TRUE /\ v = FALSE /\ [][FALSE]_<<x, v>>) => T!M!I(v)!Fair
<1>1. x = TRUE => x \in BOOLEAN  OBVIOUS
<1>2. [FALSE]_<<x, v>> => [T!M!I(v)!Flip]_<<x, v>>  BY DEF T!M!I!Flip
<1> QED BY <1>1, <1>2, PTL DEF T!M!I!Fair, T!M!EnabledWrapper, T!M!I!Flip
====
sany-rejects: Unknown operator: `T!M!EnabledWrapper'
