---- MODULE leibniz_operator_parameter_instance_hidden_stest ----
(* The operator is passed inside the instantiated module: D(a) is a'.
   The theorem is false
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
D(a) == I!Hd(a)

THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
