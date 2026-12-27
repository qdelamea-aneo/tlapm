---- MODULE subexpression_recursive_function_stest ----
(* f!(2)!1 is the function for x = 2, so it is f[1].  The parameter of the part
   replaced f, and not x. *)
EXTENDS Naturals, TLAPS
f[x \in {1, 2}] == <<IF x = 1 THEN 7 ELSE f[1], x>>
THEOREM f!(2)!1 = 2
  OBVIOUS
====
