---- MODULE subexpression_shared_declaration_stest ----
(* K!F!1 is the definition D of the enclosing module for c = 5. *)
EXTENDS NamesConstant0, TLAPS
D == <<c, 1>>
---- MODULE U ----
EXTENDS NamesConstant0
F == <<D, c>>
====
K == INSTANCE U WITH c <- 5
THEOREM K!F!1 = D
  OBVIOUS
====
