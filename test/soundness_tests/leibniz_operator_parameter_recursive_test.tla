---- MODULE leibniz_operator_parameter_recursive_test ----
(* Nothing is known about a recursive operator, whether it is passed or has an
   operator parameter. tlapm rejects all of them. *)
EXTENDS Naturals, TLAPS
VARIABLES x, y
RECURSIVE R(_, _)
R(n, a) == IF n = 0 THEN a ELSE R(n - 1, a)
Ap(op(_), a) == op(a)
D(a) == Ap(LAMBDA u : R(1, u), a)

THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
result: 3
stderr: Recursive operators not supported by TLAPS
nostderr: status:proved
