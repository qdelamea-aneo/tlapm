---- MODULE subexpression_let_instance_fact_stest ----
(* The U of P(3)!1 is the one of the instance in P, about 3: it is not the
   assumption U of this module, about c, and it has no name here. *)
EXTENDS subexpression_let_instance_fact_module, TLAPS
P(x) == LET I == INSTANCE subexpression_let_instance_fact_module WITH c <- x
        IN <<I!D, 0>>
THEOREM P(3)!1 = <<3, c = 9>>
  BY DEF U
====
sany-rejects: The theorem or assumption U cannot be named here
