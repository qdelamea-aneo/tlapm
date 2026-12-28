---- MODULE subexpression_let_label_stest ----
(* A label in a definition of a LET is not a label of the whole definition.
   L!lab is 1 = 2. *)
EXTENDS TLAPS
L == LET b == lab :: 1 = 1 IN lab :: 1 = 2
THEOREM L!lab
  OBVIOUS
====
