---- MODULE instance_enabled_hidden_prime_stest ----
(* `Hd` binds what its argument mentions, because its definition primes the
   parameter within ENABLED: the prime is in the definition of `Pr`. So the
   instance of Hd(v) is not I!Hd({y}).
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Pr(u) == u'
Hd(a) == ENABLED (v' # Pr(a))
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, Pr
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!Pr
====
