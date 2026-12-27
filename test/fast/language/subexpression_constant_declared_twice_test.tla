---- MODULE subexpression_constant_declared_twice_test ----
(* SANY prints a warning for a constant that two extended modules declare: it is
   one constant. *)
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
THEOREM P!1 = c /\ Q!1 = c
  OBVIOUS
====
====
nostderr: status:failed
