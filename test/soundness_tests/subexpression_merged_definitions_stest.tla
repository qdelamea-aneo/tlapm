---- MODULE subexpression_merged_definitions_stest ----
(* For j = 2 this says 2 = 1.  With SANY, D!2!(j) is the application of a LAMBDA
   with the parameter i.  Integers contains the definitions of Naturals; when
   they were merged, the application was replaced by i = 1, for the i that is
   bound here. *)
EXTENDS Naturals, Integers, TLAPS
D == \/ FALSE
     \/ \E i \in {1, 2} : i = 1
THEOREM \A j \in {1, 2} : \A i \in {1} : D!2!(j)
  BY DEF D
====
