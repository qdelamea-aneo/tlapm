---- MODULE subexpression_instance_operand_stest ----
(* K(64)!A!1 is P, that is 7. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
P == 7
G(x) == <<x, 0>>
A == G(P)
====
K(z) == INSTANCE Inner
THEOREM K(64)!A!1 = 64
  BY DEF K!P
====
