---- MODULE subexpression_local_label_test ----
(* The label of the definition of K is not a label of G. *)
EXTENDS TLAPS
---- MODULE Inner ----
LOCAL K(z) == <<lab :: 3, 5>>
G == <<K(7), lab :: 8>>
====
---- MODULE Outer ----
EXTENDS Inner
THEOREM G!lab = 8
  OBVIOUS
====
====
nostderr: status:failed
