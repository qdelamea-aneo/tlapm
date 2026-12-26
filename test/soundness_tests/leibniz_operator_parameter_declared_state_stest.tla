---- MODULE leibniz_operator_parameter_declared_state_stest ----
(* A declared STATE operator can stand for an operator that is not Leibniz.
   Counterexample: O(u) == ENABLED (x' = x /\ u' = 0) where x = y = 1. *)
EXTENDS TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
THEOREM ASSUME NEW STATE O(_), x = y PROVE O(x) = O(y)
<1> DEFINE D(a) == Ap(O, a)
<1> HIDE DEF D
<1>1. D(x) = D(y) OBVIOUS
<1> QED BY <1>1 DEF D, Ap
====
