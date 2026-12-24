---- MODULE instance_enabled_hidden_parameter_stest ----
(* An operator parameter under a prime inside ENABLED, hidden in the argument
   of the operator S, which is not expanded when the module is instantiated.
   In M, D(w) is ENABLED (x' = 0 /\ w' = 1), that is TRUE, and TM is valid.
   I!D(z) is ENABLED (x' = 0 /\ z' = 1) with x renamed: TRUE as well, and not
   z = 1.  NotOne is false in a state where z = 0; with I!TM it gave z = 1. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLES x, w
S(u) == u
D(p) == ENABLED (x' = 0 /\ S(p)' = 1)
THEOREM TM == D(w)
BY ExpandENABLED DEF D, S
====

VARIABLES y, z
I == INSTANCE M WITH x <- y, w <- z

THEOREM NotOne == I!D(z) <=> (z = 1)
BY ExpandENABLED DEF I!D, I!S
====
