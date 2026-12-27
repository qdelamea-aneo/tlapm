---- MODULE subexpression_instance_let_stest ----
(* The definition d of J!T is <<5>>: c is the constant of Inner. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
CONSTANT c
T == LET d == <<c>> IN <<d, 2>>
====
c == 100
J == INSTANCE Inner WITH c <- 5
THEOREM J!T!:!d = <<100>>
  BY DEF c
====
