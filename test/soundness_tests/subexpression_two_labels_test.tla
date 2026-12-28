---- MODULE subexpression_two_labels_test ----
(* D!lab has two meanings: SANY refuses this module. *)
EXTENDS TLAPS
D == (lab :: 1 = 1) /\ (lab :: 1 = 2)
THEOREM D!lab
  OBVIOUS
====
parser: tlapm
result: 3
stderr: The label lab occurs more than once
