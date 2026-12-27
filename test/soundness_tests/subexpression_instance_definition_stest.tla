---- MODULE subexpression_instance_definition_stest ----
(* The first part of I!A is I!B, that is <<c, 2>>, and not B, which is c.  Both
   are visible in Outer. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT c
B == c
A == <<B, 1>>
====
---- MODULE Outer ----
EXTENDS Inner
I == INSTANCE Inner WITH c <- <<c, 2>>
THEOREM I!A!1 = c
  BY DEF B, I!B
====
====
