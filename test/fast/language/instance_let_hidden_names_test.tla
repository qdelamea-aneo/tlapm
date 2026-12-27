---- MODULE instance_let_hidden_names_test ----
(* J!G mentions the D of the first module, that another D hides here. *)
EXTENDS TLAPS
---- MODULE Second ----
D == 2
====
---- MODULE Outer ----
EXTENDS instance_let_names_module_first
---- MODULE User ----
EXTENDS Second
THEOREM (LET J == INSTANCE instance_let_names_module WITH c <- 3 IN J!G[1]) = 1
  OBVIOUS
====
====
====
nostderr: status:failed
