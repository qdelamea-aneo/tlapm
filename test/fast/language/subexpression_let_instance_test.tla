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
(* The parameter of J!F is not that of P. *)
P(p) == LET J == INSTANCE subexpression_let_instance_module WITH c <- p IN J!F(4)
THEOREM P(3) = <<3, 4>>
  BY DEF P
(* The same, from outside of the LET, where the module is also extended. *)
---- MODULE Outside ----
EXTENDS subexpression_let_instance_module
S(x) == LET J(k) == INSTANCE subexpression_let_instance_module WITH c <- <<x, k>>
        IN  <<J(7)!W!1, J(7)!W>>
Q(x) == LET J(k) == INSTANCE subexpression_let_instance_module WITH c <- <<k, x>>
        IN  <<S(J(8)!B)!1!1, J(9)!W!1>>
THEOREM S(3)!1!1 = <<<<3, 7>>, 1>> /\ S(3)!1!2 = <<<<<<3, 7>>, 1>>, 2>>
  BY DEF A, B
THEOREM Q(5)!1!1 = <<<<<<8, 5>>, 7>>, 1>> /\ Q(5)!1!2 = <<<<9, 5>>, 1>>
  BY DEF A, B
====
====
nostderr: status:failed
