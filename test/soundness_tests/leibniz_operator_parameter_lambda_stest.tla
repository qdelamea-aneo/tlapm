---- MODULE leibniz_operator_parameter_lambda_stest ----
(* As leibniz_operator_parameter_named_stest, with a LAMBDA, which passes on the
   operator parameter of the definition in which it is written. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
Nest(op(_), a) == Ap(LAMBDA t : Ap(op, t), a)
D(a) == Nest(LAMBDA u : u', a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
