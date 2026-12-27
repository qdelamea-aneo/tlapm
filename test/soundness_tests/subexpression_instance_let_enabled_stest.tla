---- MODULE subexpression_instance_let_enabled_stest ----
(* The definition d of J!T is TRUE: ENABLED is about a next value of x, not of
   the constant 5. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
VARIABLE x
T == LET d == ENABLED (x' # x) IN <<d, 2>>
====
J == INSTANCE Inner WITH x <- 5
THEOREM ~ J!T!:!d
  BY ExpandENABLED
====
sany-rejects: instantiated ENABLED
