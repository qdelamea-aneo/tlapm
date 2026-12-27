---- MODULE subexpression_instance_constant_twice_stest ----
(* The constant c of Both is one constant, although Left and Right declare it:
   I!Q!1 is 5, and not the c of Main. *)
EXTENDS TLAPS, Integers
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
====
---- MODULE Main ----
EXTENDS Both
I == INSTANCE Both WITH c <- 5
ASSUME C == c = 6
THEOREM I!P!1 # I!Q!1
  BY C
====
====
