---- MODULE leibniz_operator_parameter_let_nested_stest ----
(* The operator parameter of `G` is passed on in the body of `G`, and the
   operator that is not Leibniz is given where `G` is applied: D(a) is a'.
   The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
D(a) == LET G(op(_)) == Ap(op, a) IN G(LAMBDA u : u')
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
