---- MODULE leibniz_operator_parameter_enabled_stest ----
(* D(a) is ENABLED (x' = x /\ a' = 0): for a = x it is x = 0, for a = y it is
   TRUE. The theorem is false where x = y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == Ap(LAMBDA u : ENABLED (x' = x /\ u' = 0), a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
