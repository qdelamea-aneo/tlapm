---- MODULE instance_enabled_hidden_prime_let_stest ----
(* As instance_enabled_hidden_prime_stest, with operators of a LET.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Hd(a) == LET P(u) == u' IN LET H(u) == ENABLED (v' # P(u)) IN H(a)
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd
====
