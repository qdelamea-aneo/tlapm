---- MODULE instance_enabled_hidden_parameter_action_stest ----
(* An operator parameter inside ENABLED, hidden in the argument of S, applied
   to an action-level argument.  I!D(z') is ENABLED (x' = 0 /\ z' = 1) with x
   renamed, that is TRUE: ENABLED binds the z' of the argument.  NotOne is
   false for a step with z' = 0; with I!TM it gave z' = 1. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLES x, w
S(u) == u
D(p) == ENABLED (x' = 0 /\ S(p) = 1)
THEOREM TM == D(w')
BY ExpandENABLED DEF D, S
====

VARIABLES y, z
I == INSTANCE M WITH x <- y, w <- z

THEOREM NotOne == I!D(z') <=> (z' = 1)
BY ExpandENABLED DEF I!D, I!S
====
