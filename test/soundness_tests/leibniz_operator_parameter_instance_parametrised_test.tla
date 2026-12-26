---- MODULE leibniz_operator_parameter_instance_parametrised_test ----
(* A parameter of the instance can stand for an operator that is not Leibniz. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

VARIABLES x, y
Ap(op(_), a) == op(a)
I(q(_)) == INSTANCE M WITH a <- x, b <- y, F <- LAMBDA u : Ap(q, u)

THEOREM TRUE
OBVIOUS
====
result: 3
stderr: A non-Leibniz operator substituted for 'F'
sany-rejects: TLAPM cannot handle operators as instance arguments
