---- MODULE subexpression_let_instance_test ----
(* The definitions of an INSTANCE in a LET mention each other. *)
EXTENDS TLAPS, Integers
THEOREM LET x == 3 J == INSTANCE subexpression_let_instance_module WITH c <- x IN J!W = <<<<3, 1>>, 2>>
  OBVIOUS
THEOREM \A n : LET J == INSTANCE subexpression_let_instance_module WITH c <- n
               IN  J!W!1 = <<n, 1>> /\ J!T!:!d = <<n, n>>
  OBVIOUS
THEOREM \A n : LET J(k) == INSTANCE subexpression_let_instance_module WITH c <- <<n, k>>
               IN  J(7)!F(8)!1 = <<n, 7>> /\ J(7)!A!1 = <<n, 7>>
  OBVIOUS
====
nostderr: status:failed
