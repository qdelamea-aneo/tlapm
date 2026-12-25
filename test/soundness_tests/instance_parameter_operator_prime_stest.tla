---- MODULE instance_parameter_operator_prime_stest ----
(* A parameter is substituted for the CONSTANT c, which is primed inside
   ENABLED, but the prime is in the body of the operator P.  J(y)!D reads
   ENABLED (y' # y), that is TRUE.  SANY rejects J(y)!D. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
VARIABLE x
P(z) == z'
D == ENABLED (P(c) # c)
====

VARIABLE y
J(a) == INSTANCE M WITH c <- a, x <- y

THEOREM Wrong == ~ J(y)!D
BY ExpandENABLED DEF J!D
====
sany-rejects: Level error in applying operator J!D:
