---- MODULE subexpression_instance_parameter_stest ----
(* I!B(TRUE)!2 is the substitute p of x, not the parameter p of B. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT x
B(p) == p /\ x
====
p == FALSE
I == INSTANCE Inner WITH x <- p
THEOREM I!B(TRUE)!2
  OBVIOUS
====
