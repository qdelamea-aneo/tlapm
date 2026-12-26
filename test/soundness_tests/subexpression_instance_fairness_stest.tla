---- MODULE subexpression_instance_fairness_stest ----
(* I!B!1 is u, the subscript of WF.  It was read as the left-hand side of the
   implication that WF stands for: <>[]ENABLED <<u' = 1>>_u, which is stable. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE x
B == WF_x(x' = 1)
====
VARIABLE u
I == INSTANCE Inner WITH x <- u
THEOREM I!B!1 => [](I!B!1)
  BY PTL DEF I!B
====
