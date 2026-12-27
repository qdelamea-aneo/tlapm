---- MODULE instance_let_recursive_function_parameter_stest ----
(* J(7)!f[2] is J(7)!f[1], that is 7. *)
EXTENDS Naturals, TLAPS
f == [x \in {1, 2} |-> 8]
THEOREM (LET J(d) == INSTANCE instance_let_recursive_function_parameter_module WITH c <- d
         IN  J(7)!f[2]) = 8
  BY DEF f
====
