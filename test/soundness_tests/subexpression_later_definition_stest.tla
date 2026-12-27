---- MODULE subexpression_later_definition_stest ----
(* The part d of T is 1, also in a submodule and after another d. *)
EXTENDS TLAPS, Integers
T == LET d == 1 IN <<d, 3>>
d == 2
V == T!:!d
THEOREM V = 2
  BY DEF V, d
---- MODULE Inner ----
THEOREM T!:!d = 2
  BY DEF d
====
====
