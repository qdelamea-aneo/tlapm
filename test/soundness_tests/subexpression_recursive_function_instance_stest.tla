---- MODULE subexpression_recursive_function_instance_stest ----
(* The f of the part is I!f. *)
EXTENDS Naturals, TLAPS
---- MODULE Inner ----
f[x \in {1, 2}] == <<IF x = 1 THEN 7 ELSE f[1], x>>
====
f == [x \in {1, 2} |-> 8]
I == INSTANCE Inner
THEOREM I!f!(2)!1 = 8
  BY DEF f
====
