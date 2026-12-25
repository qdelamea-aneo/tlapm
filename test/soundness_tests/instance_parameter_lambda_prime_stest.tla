---- MODULE instance_parameter_lambda_prime_stest ----
(* As instance_parameter_operator_prime_stest: the prime is in a LAMBDA that
   is the argument of a second-order operator.  J(y)!D reads ENABLED (y' # y),
   that is TRUE.  SANY rejects J(y)!D. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
VARIABLE x
Q(Op(_)) == Op(c)
D == ENABLED Q(LAMBDA u : u' # u)
====

VARIABLE y
J(a) == INSTANCE M WITH c <- a, x <- y

THEOREM Wrong == ~ J(y)!D
BY ExpandENABLED DEF J!D
====
sany-rejects: Level error in applying operator J!D:
