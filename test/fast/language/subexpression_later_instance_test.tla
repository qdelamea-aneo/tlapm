---- MODULE subexpression_later_instance_test ----
(* I!F!1 is the assumption I!A, and I!G!1 is I!D.  They are not called A and D
   before INSTANCE U. *)
EXTENDS TLAPS
CONSTANT c
---- MODULE U ----
ASSUME A == c # 1
D == 5
F == <<A, 2>>
G == <<D, 2>>
====
---- MODULE V ----
EXTENDS U
====
I == INSTANCE V
THEOREM I!F!1 = I!A
  OBVIOUS
THEOREM I!F!1 = (c # 1)
  BY DEF I!A
THEOREM I!G!1 = 5
  BY DEF I!D
H == LET K == INSTANCE U IN K!G!1
THEOREM H = 5
  BY DEF H, I!D
INSTANCE U
THEOREM I!F!1 = A
  BY DEF I!A, A
THEOREM I!G!1 = D
  BY DEF I!D, D
====
nostderr: status:failed
