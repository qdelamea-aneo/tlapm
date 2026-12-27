---- MODULE subexpression_first_meaning_stest ----
(* NamesOne defines D == 1, NamesTwo defines D == 2 and E == <<D>>.  Here D is 1. *)
EXTENDS NamesOne, NamesTwo, TLAPS
THEOREM E!1 = 1
  BY DEF D
====
