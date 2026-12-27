---- MODULE subexpression_recursive_function_let_stest ----
(* The f of the part is the one that the LET defines. *)
EXTENDS Naturals, TLAPS
F == LET f[x \in {1, 2}] == <<IF x = 1 THEN 7 ELSE f[1], x>> IN f[2]
f == [x \in {1, 2} |-> 8]
THEOREM F!:!f!(2)!1 = 8
  BY DEF f
====
