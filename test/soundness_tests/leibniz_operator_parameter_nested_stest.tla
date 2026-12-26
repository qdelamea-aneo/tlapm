---- MODULE leibniz_operator_parameter_nested_stest ----
(* The LAMBDA that is passed is not Leibniz because of an operator that it
   passes itself: D(a) is a'.  The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == Ap(LAMBDA u : Ap(LAMBDA t : t', u), a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
