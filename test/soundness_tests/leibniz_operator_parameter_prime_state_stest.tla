---- MODULE leibniz_operator_parameter_prime_state_stest ----
(* The prime of D(x) is that of the operator that is passed too: D(x)' is
   <<x', y'>> and D(x') is <<x', y>>. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == Ap(LAMBDA u : <<u, y>>, a)

THEOREM D(x)' = D(x')
OBVIOUS
====
