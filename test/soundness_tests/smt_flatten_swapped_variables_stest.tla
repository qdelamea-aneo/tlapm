---- MODULE smt_flatten_swapped_variables_stest ----
(* The SMT encoding used one symbol for the two functions, with the bound
   variables that they mention as arguments in the order of the quantifier. *)
EXTENDS TLAPS
THEOREM \A y, z : [u \in {1} |-> <<y, z>>] = [u \in {1} |-> <<z, y>>]
  BY SMT
====
