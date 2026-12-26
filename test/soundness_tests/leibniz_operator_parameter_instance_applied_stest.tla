---- MODULE leibniz_operator_parameter_instance_applied_stest ----
(* The operator with the operator parameter is that of an instance: D(a) is
   a'.  The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE v
Pr(u) == u'
Ap(op(_), a) == op(a)
Hd(a) == Ap(Pr, a)
====

VARIABLES x, y
I == INSTANCE M WITH v <- x
Pr(u) == u'
Ap(op(_), a) == op(a)
D(a) == I!Ap(Pr, a)

THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
