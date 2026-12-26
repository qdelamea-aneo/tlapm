---- MODULE leibniz_operator_parameter_let_passed_stest ----
(* The operator that is passed is defined in a LET: D(a) is a'.
   The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == LET H(u) == u' IN Ap(H, a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
