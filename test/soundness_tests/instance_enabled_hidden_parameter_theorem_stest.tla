---- MODULE instance_enabled_hidden_parameter_theorem_stest ----
(* As instance_enabled_hidden_parameter_stest, for the imported theorem.
   In M, E is ENABLED (x' = 0 /\ x' = 1), that is FALSE, and TM is valid.
   F is ENABLED (x' = 0 /\ w' = 1), that is TRUE.  With x <- y, w <- y both
   were the same application I!D(y).  Same is false. *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLES x, w
S(u) == u
D(p) == ENABLED (x' = 0 /\ S(p)' = 1)
E == D(x)
F == D(w)
THEOREM TM == ~E
BY ExpandENABLED DEF E, D, S
THEOREM TF == F
BY ExpandENABLED DEF F, D, S
====

VARIABLE y
I == INSTANCE M WITH x <- y, w <- y

THEOREM Same == I!E <=> I!F
BY DEF I!E, I!F
====
