---- MODULE subexpression_hidden_by_theorem_stest ----
(* A!1 is the B of First, that is 1. In Inner, B is a theorem of Third. *)
EXTENDS TLAPS, Integers
---- MODULE First ----
B == 1
A == <<B, 0>>
====
---- MODULE Third ----
THEOREM B == 2 = 2
  OBVIOUS
====
---- MODULE Second ----
INSTANCE Third
====
---- MODULE Main ----
EXTENDS First
---- MODULE Inner ----
EXTENDS Second
THEOREM A!1 = TRUE
  BY DEF B
====
====
====
sany-rejects: Another meaning of B hides the one needed here
