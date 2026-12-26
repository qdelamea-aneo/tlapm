---- MODULE subexpression_instance_fairness_test ----
(* The operands of WF and SF in definitions of an instantiated module. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE x
CONSTANT c
B == WF_x(x' = c /\ x = 0)
S == SF_<<x, c>>(x' = c)
F(p) == (WF_x(x' = p) /\ x = 0) /\ TRUE
====
VARIABLE u
K == {}
I == INSTANCE Inner WITH x <- <<u, u>>, c <- K
THEOREM I!B!1 = <<u, u>>
  OBVIOUS
THEOREM I!B!2 => <<u, u>>' = K
  BY DEF K
THEOREM I!B!2!2 <=> <<u, u>> = 0
  OBVIOUS
THEOREM I!S!1 = <<<<u, u>>, K>> /\ (I!S!2 <=> <<u, u>>' = K)
  OBVIOUS
THEOREM I!F(3)!1!1!1 = <<u, u>> /\ (I!F(3)!1!1!2 <=> <<u, u>>' = 3)
  OBVIOUS
THEOREM I!F(3)!1!2 <=> <<u, u>> = 0
  OBVIOUS
====
nostderr: status:failed
