---- MODULE instance_enabled_operator_parameter_prime_stest ----
(* As instance_enabled_operator_parameter_named_stest, where the operator that
   binds the prime is outside.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Ap(op(_), a) == op(a)
Hd(a) == ENABLED (v' = v /\ Ap(LAMBDA u : v' # u', a))
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, Ap
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!Ap
====
