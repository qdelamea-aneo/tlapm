---- MODULE leibniz_operator_parameter_named_stest ----
(* `Ap` is Leibniz in `a` only if `op` is, and `D` passes an operator that is
   not, through two definitions: D(a) is a'.  The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Pr(u) == u'
Ap(op(_), a) == op(a)
Nest(op(_), a) == Ap(op, a)
D(a) == Nest(Pr, a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
