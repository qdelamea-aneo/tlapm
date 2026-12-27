---- MODULE subexpression_first_meaning_test ----
(* Parts of definitions that use a D which has no name here.  NamesOne defines
   D == 1, NamesTwo defines D == 2 and E == <<D>>. *)
EXTENDS NamesOne, NamesTwo, TLAPS
L == <<D, 3>>
THEOREM E!1 = 2 /\ L!1 = D
  OBVIOUS
---- MODULE V ----
EXTENDS NamesTwo
THEOREM E!1 = D
  OBVIOUS
THEOREM E!1 = 2 /\ L!1 = 1
  BY DEF D
====
I == INSTANCE V
THEOREM I!E!1 = 2
  BY DEF I!D
====
nostderr: status:failed
