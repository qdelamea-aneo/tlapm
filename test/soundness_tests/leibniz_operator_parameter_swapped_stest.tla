---- MODULE leibniz_operator_parameter_swapped_stest ----
(* Only the second operator that `Sw` gets is applied to `b`, but `Two` gets the
   operators in the other order. D(a) is <<0, a'>>.  The theorem is false
   for a step from x = y = 0 to x = 0, y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Id(u) == u
Pr(u) == u'
Two(f(_), g(_), a, b) == <<f(a), g(b)>>
Sw(f(_), g(_), a, b) == Two(g, f, a, b)
D(a) == Sw(Pr, Id, 0, a)
THEOREM ASSUME x = y PROVE D(x) = D(y)
OBVIOUS
====
