---- MODULE smt_record_field_names_stest ----
(* The SMT encoding joined the names of the fields with an underscore: both
   records were built by Record_a_b_c. *)
EXTENDS TLAPS
THEOREM [a_b |-> 1, c |-> 2] = [a |-> 1, b_c |-> 2]
  BY SMT
====
