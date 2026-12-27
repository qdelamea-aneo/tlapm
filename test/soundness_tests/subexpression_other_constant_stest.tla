---- MODULE subexpression_other_constant_stest ----
(* P!1 is the constant c of this module, and R!1 the constant c of Inner, which
   is another one: Inner does not contain the declaration that follows it. *)
EXTENDS TLAPS
---- MODULE Inner ----
CONSTANT c
R == <<c, 1>>
====
CONSTANT c
P == <<c, 1>>
---- MODULE Outer ----
EXTENDS Inner
THEOREM P!1 = R!1
  OBVIOUS
====
====
sany-rejects: Another meaning of c hides the one needed here
