---- MODULE instance_let_theorem_name_definition_stest ----
(* The theorem Q in D is the one of the instantiated module, that is TRUE. *)
EXTENDS TLAPS
Q == 5
D == LET J == INSTANCE instance_let_theorem_name_definition_module IN J!G
THEOREM D = <<5, 2>>
  BY DEF Q, D
====
