---- MODULE subexpression_hidden_definition_stest ----
(* A!1 is the B of First, that is 1. In Inner, B is that of Second. *)
EXTENDS TLAPS, Integers
---- MODULE First ----
B == 1
A == <<B, 0>>
====
---- MODULE Second ----
B == 2
====
---- MODULE Main ----
EXTENDS First
---- MODULE Inner ----
EXTENDS Second
THEOREM A!1 = 2
  BY DEF B
====
====
====
sany-rejects: Another meaning of B hides the one needed here
