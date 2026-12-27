---- MODULE subexpression_instance_argument_stest ----
(* The first part of I(k)!A is I(k)!B, that is k. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT c
B == c
A == <<B, 1>>
====
I(k) == INSTANCE Inner WITH c <- k
THEOREM ASSUME NEW x, NEW y PROVE I(x)!A!1 = I(y)!A!1
  OBVIOUS
====
