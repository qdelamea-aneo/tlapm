---- MODULE leibniz_operator_parameter_target_twice_stest ----
(* The operator that is passed contains the argument, not under a prime, and is
   applied to it, under a prime: D(a) is a' = a.  The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == Ap(LAMBDA u : u' = a, a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
