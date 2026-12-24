---- MODULE instance_time_nested_hyp_formula_stest ----
(* The name of the imported theorem used as a formula.  The theorem is
   false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
<1>1. I!L /\ TRUE  BY I!L
<1> QED BY <1>1, PTL
====
