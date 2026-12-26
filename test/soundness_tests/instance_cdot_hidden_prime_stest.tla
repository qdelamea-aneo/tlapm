---- MODULE instance_cdot_hidden_prime_stest ----
(* As instance_enabled_hidden_prime_stest, for \cdot.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Pr(u) == u'
Hd(a) == (v' # Pr(a)) \cdot TRUE
D == Hd(v)
THEOREM L == ~D
BY ExpandCdot DEF D, Hd, Pr
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandCdot DEF I!D, I!Hd, I!Pr
====
