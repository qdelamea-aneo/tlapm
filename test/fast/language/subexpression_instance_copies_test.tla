---- MODULE subexpression_instance_copies_test ----
(* The parts of a definition of an instance mention the definitions of this
   instance. *)
EXTENDS TLAPS, Integers
---- MODULE Base ----
CONSTANT n
Q == n
====
---- MODULE Inner ----
CONSTANT c
B == c
J == INSTANCE Base WITH n <- <<c, 1>>
INSTANCE Base WITH n <- <<c, 2>>
A == <<B, J!Q, Q>>
W == <<A, 1>>
F(p) == <<B, p>>
T(p) == LET d == <<B, c, p>> IN <<d, 1>>
====
---- MODULE Constants ----
B == 1
A == <<B, 2>>
T(p) == LET d == <<B, p>> IN <<d, 2>>
====
I == INSTANCE Inner WITH c <- 5
K(a) == INSTANCE Inner WITH c <- a
THEOREM I!A!1 = 5 /\ I!A!2 = <<5, 1>> /\ I!A!3 = <<5, 2>>
  BY DEF I!B, I!J!Q, I!Q
THEOREM K(3)!A!1 = 3 /\ K(3)!A!2 = <<3, 1>> /\ K(3)!A!3 = <<3, 2>>
  BY DEF K!B, K!J!Q, K!Q
THEOREM \A x : K(x)!F(7)!1 = x /\ K(x)!A => K(x)!W!1
  BY DEF K!B, K!W
THEOREM K(3)!T(4)!:!d = <<3, 3, 4>>
  BY DEF K!B
B == 7
C == INSTANCE Constants
D(a) == INSTANCE Constants
THEOREM C!A!1 = 1 /\ C!T(3)!:!d = <<1, 3>>
  BY DEF C!B
THEOREM D(4)!A!1 = 1 /\ D(4)!T(3)!:!d = <<1, 3>>
  BY DEF D!B
---- MODULE Outer ----
EXTENDS Inner
L == INSTANCE Inner WITH c <- <<c, 5>>
E == INSTANCE Inner
THEOREM L!A!1 = <<c, 5>> /\ A!1 = c /\ E!A!1 = c
  BY DEF L!B, E!B, B
====
====
nostderr: status:failed
