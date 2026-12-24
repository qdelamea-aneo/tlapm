---- MODULE instance_parameter_enabled_cdot_stest ----
(* As instance_parameter_cdot_stest, with ENABLED around the \cdot.
   J(y)!E reads ENABLED (y' # y), that is TRUE.  SANY rejects J(y)!E. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
VARIABLE x
E == ENABLED ((x' # x) \cdot (x = c /\ x' = x))
====

VARIABLE y
J(a) == INSTANCE M WITH c <- a, x <- y

THEOREM Wrong == ~ J(y)!E
BY ExpandCdot, ExpandENABLED DEF J!E
====
sany-rejects: Level error in applying operator J!E:
