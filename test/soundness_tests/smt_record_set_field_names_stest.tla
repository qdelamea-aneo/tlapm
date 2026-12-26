---- MODULE smt_record_set_field_names_stest ----
(* The same as smt_record_field_names_stest for sets of records. *)
EXTENDS TLAPS
THEOREM [a_b : {1}, c : {2}] = [a : {1}, b_c : {2}]
  BY SMT
====
