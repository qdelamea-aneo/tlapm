---- MODULE instance_operator_leibniz_pragma_test ----
(* As instance_operator_leibniz_test, with an operator that has a back-end
   pragma. *)
---- MODULE M ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

VARIABLES x, y
P(u) == u' (*{ by (prover:"smt3") }*)
J == INSTANCE M WITH a <- x, b <- y, F <- LAMBDA u : P(u)

THEOREM x = y => x' = y'
BY J!L DEF P

====
parser: tlapm
result: 3
stderr: Error in instantiating module 'M': A non-Leibniz operator substituted for 'F'
