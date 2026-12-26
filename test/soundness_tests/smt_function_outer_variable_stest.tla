---- MODULE smt_function_outer_variable_stest ----
(* The same as smt_function_arguments_stest: c was read as the tuple of the
   arguments. *)
EXTENDS TLAPS
THEOREM \A c : <<1, 1>> \in {} \cup {[x \in {1}, y \in {1} |-> c][1, 1]}
  BY SMT
====
