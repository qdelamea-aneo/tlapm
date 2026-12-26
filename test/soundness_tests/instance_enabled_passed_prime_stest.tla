---- MODULE instance_enabled_passed_prime_stest ----
(* As instance_enabled_hidden_prime_stest, where the operator that primes is
   passed to the definition that contains ENABLED.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Pr(u) == u'
Hd(op(_), a) == ENABLED (v' # op(a))
D == Hd(Pr, v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, Pr
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!Pr
====
