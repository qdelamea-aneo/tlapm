---- MODULE subexpression_constant_declared_twice_test ----
(* The constants of Left and Right are two constants, and the name stands for the
   one of Left.  Parts of definitions that mention the other one have no name
   for it, see subexpression_constant_declared_twice_stest. *)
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
THEOREM P!1 = c /\ Q!2 = 2
  OBVIOUS
====
====
nostderr: status:failed
