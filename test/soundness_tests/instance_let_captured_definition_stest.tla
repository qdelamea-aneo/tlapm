---- MODULE instance_let_captured_definition_stest ----
(* The H in the assumption Q is the definition, that is 1, and not the
   identifier that G binds.  So J!G is TRUE. *)
EXTENDS TLAPS, instance_let_captured_definition_module_first
THEOREM ~ (LET J == INSTANCE instance_let_captured_definition_module IN J!G)
  BY DEF H
====
sany-rejects: is not the one that has this name here
