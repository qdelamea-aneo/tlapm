---- MODULE subexpression_instance_operand_test ----
(* The first operand of G(P) in an instance with parameters is P. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
P == 7
G(x, y) == <<x, y>>
A == G(P, 8)
a ++ b == <<a, b>>
B == 1 ++ 2
====
---- MODULE Middle ----
K(z) == INSTANCE Inner
C(w) == K(w)!G(5, 6)
====
K(z) == INSTANCE Inner
THEOREM K(64)!A!1 = 7 /\ K(64)!A!2 = 8 /\ K(64)!B!<< = 1 /\ K(64)!B!2 = 2
  BY DEF K!P
(* These three operands are written in Middle. *)
L(y) == INSTANCE Middle
THEOREM L(9)!C(8)!1 = 8 /\ L(9)!C(8)!2 = 5
  OBVIOUS
====
nostderr: status:failed
