---- MODULE instance_enabled_hidden_prime_passed_stest ----
(* As instance_enabled_hidden_prime_stest, where the operator that primes is
   passed to another one, which is hidden in a definition.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Pr(u) == u'
Ap(op(_), a) == op(a)
PrAp(u) == Ap(Pr, u)
Hd(a) == ENABLED (v' # PrAp(a))
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, PrAp, Ap, Pr
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!PrAp, I!Ap, I!Pr
====
