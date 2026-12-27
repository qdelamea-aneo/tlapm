---- MODULE subexpression_instance_local_test ----
(* The parts of D mention the + of a LOCAL INSTANCE, which is the one of this
   module, the definition R, which three instances have, and a LOCAL
   definition, which has no name here. *)
EXTENDS Naturals, TLAPS
H == 3
I == INSTANCE subexpression_instance_local_module
J == INSTANCE subexpression_instance_local_module
THEOREM I!D!1 = 3 /\ I!D!1!2 = 2
  OBVIOUS
THEOREM J!D!2 = 1
  BY DEF I!R, J!R
K == INSTANCE subexpression_instance_local_module
====
nostderr: status:failed
