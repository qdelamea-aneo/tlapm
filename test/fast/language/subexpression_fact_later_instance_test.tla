---- MODULE subexpression_fact_later_instance_test ----
(* I!F!1 is the assumption I!A.  It is not called A before INSTANCE U. *)
EXTENDS TLAPS
CONSTANT c
---- MODULE U ----
ASSUME A == c # 1
F == <<A, 2>>
====
---- MODULE V ----
EXTENDS U
====
I == INSTANCE V
THEOREM I!F!1 = I!A
  OBVIOUS
THEOREM I!F!1 = (c # 1)
  BY DEF I!A
INSTANCE U
THEOREM I!F!1 = A
  BY DEF I!A, A
====
nostderr: status:failed
