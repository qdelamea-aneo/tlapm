---- MODULE subexpression_instance_submodule_stest ----
(* B uses the constant c of Outer, so I!K!A!1 is I!K!B, that is 5, although B is
   visible in Main. *)
EXTENDS TLAPS, Integers
---- MODULE Outer ----
CONSTANT c
---- MODULE Inner ----
B == c
A == <<B, 1>>
====
K == INSTANCE Inner
====
---- MODULE Main ----
EXTENDS Outer
INSTANCE Inner
I == INSTANCE Outer WITH c <- 5
ASSUME C == c = 6
THEOREM I!K!A!1 # 5
  BY C DEF B
====
====
