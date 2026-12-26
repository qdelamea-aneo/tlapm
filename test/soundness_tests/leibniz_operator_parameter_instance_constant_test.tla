---- MODULE leibniz_operator_parameter_instance_constant_test ----
(* The operator that replaces the constant `F` is not Leibniz because of the
   operator that it passes to `Ap`: Pr2(u) is u'.  The theorem is false for a
   step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

VARIABLES x, y
Ap(op(_), a) == op(a)
Pr2(u) == Ap(LAMBDA t : t', u)

I == INSTANCE M WITH a <- x, b <- y, F <- Pr2

THEOREM x = y => x' = y'
BY I!L DEF Pr2, Ap
====
result: 3
stderr: A non-Leibniz operator substituted for 'F'
