---- MODULE instance_cdot_hidden_parameter_stest ----
(* An operator parameter in the second argument of \cdot, hidden in the
   argument of S.  In M, D(w) is (x' = 0) \cdot (x' = x /\ w = 1), where w is
   read in the intermediate state: D(w) is x' = 0, and TM is valid.
   I!D(z) is y' = 0 as well.  Current is false for a step with y' = 0 from a
   state with z = 0; with I!TM it gave y' = 0 => z = 1. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLES x, w
S(u) == u
D(p) == (x' = 0) \cdot (x' = x /\ S(p) = 1)
THEOREM TM == D(w) <=> (x' = 0)
BY ExpandCdot DEF D, S
====

VARIABLES y, z
I == INSTANCE M WITH x <- y, w <- z

THEOREM Current == I!D(z) <=> (y' = 0 /\ z = 1)
BY ExpandCdot DEF I!D, I!S
====
