---- MODULE instance_let_hidden_definition_stest ----
(* The D in J!G is the one of the first module, that is 1, and not the one of
   Second. *)
EXTENDS TLAPS
---- MODULE Second ----
D == 2
====
---- MODULE Outer ----
EXTENDS instance_let_hidden_definition_module_first
---- MODULE User ----
EXTENDS Second
THEOREM (LET J == INSTANCE instance_let_hidden_definition_module IN J!G) = <<2, 5>>
  BY DEF D
====
====
====
