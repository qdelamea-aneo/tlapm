---- MODULE instance_enabled_passed_prime_variable_stest ----
(* As instance_enabled_passed_prime_stest, where the operator is applied to a
   variable of the module, not to an argument.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Pr(u) == u'
Hd(op(_)) == ENABLED (v' # op(v))
D == Hd(Pr)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, Pr
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!Pr
====
