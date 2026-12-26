---- MODULE leibniz_operator_parameter_prime_enabled_stest ----
(* The prime of D(x) does not move to the argument: `op` is not Leibniz.
   D(x) is ENABLED (x' = x /\ x' = 0), that is x = 0, and D(y) is TRUE. In a
   step to x = y = 1 the two sides of the conclusion differ. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == Ap(LAMBDA u : ENABLED (x' = x /\ u' = 0), a)

THEOREM ASSUME x' = y' PROVE D(x)' = D(y)'
OBVIOUS
====
