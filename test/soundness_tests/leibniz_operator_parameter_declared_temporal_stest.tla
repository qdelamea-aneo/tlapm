---- MODULE leibniz_operator_parameter_declared_temporal_stest ----
(* A declared TEMPORAL operator can stand for an operator that is not Leibniz.
   Counterexample: O(u) == [](u = x) where x = y = 0 now and y = 1 later. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
THEOREM ASSUME NEW TEMPORAL O(_), x = y PROVE O(x) <=> O(y)
<1> DEFINE D(a) == Ap(O, a)
<1> HIDE DEF D
<1>1. D(x) <=> D(y) OBVIOUS
<1> QED BY <1>1 DEF D, Ap
====
