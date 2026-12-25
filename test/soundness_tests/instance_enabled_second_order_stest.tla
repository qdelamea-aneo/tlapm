---- MODULE instance_enabled_second_order_stest ----
(* An operator with a parameter under a prime inside ENABLED, passed to a
   second-order operator that applies it to the variables of the module.
   In M, E is D(x) /\ D(w), that is
   ENABLED (x' = 0 /\ x' = 1) /\ ENABLED (x' = 0 /\ w' = 1): FALSE.
   I!E was I!Two(I!D), read as y = 1 /\ z = 1.  Wrong is false in a state
   with y = z = 1. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLES x, w
S(u) == u
D(p) == ENABLED (x' = 0 /\ S(p)' = 1)
Two(Op(_)) == Op(x) /\ Op(w)
E == Two(D)
====

VARIABLES y, z
I == INSTANCE M WITH x <- y, w <- z

THEOREM Wrong == I!E <=> (y = 1 /\ z = 1)
BY ExpandENABLED DEF I!E, I!Two, I!D, I!S
====
