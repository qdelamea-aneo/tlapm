---- MODULE subexpression_constant_declared_twice_stest ----
(* Q!1 is the constant c of Right, and not the one of Left, which the name c
   stands for. *)
EXTENDS TLAPS
---- MODULE Left ----
CONSTANT c
P == <<c, 1>>
====
---- MODULE Right ----
CONSTANT c
Q == <<c, 2>>
====
---- MODULE Both ----
EXTENDS Left, Right
THEOREM Q!1 = c
  OBVIOUS
====
====
sany-rejects: Another meaning of c hides the one needed here
