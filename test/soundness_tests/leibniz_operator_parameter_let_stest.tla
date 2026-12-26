---- MODULE leibniz_operator_parameter_let_stest ----
(* The operator parameter is that of an operator of a LET: D(a) is a'.
   The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Pr(u) == u'
D(a) == LET H(q(_)) == q(a) IN H(Pr)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
