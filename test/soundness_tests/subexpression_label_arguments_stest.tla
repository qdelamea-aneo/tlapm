---- MODULE subexpression_label_arguments_stest ----
(* The arguments of a label are given in its order, which need not be the order
   of the quantifiers.  This is <<3, 1, 2>> = <<1, 2, 3>>. *)
EXTENDS TLAPS
R == \A u : \E v : \A w : lab(w, u, v) :: (<<u, v, w>> = <<1, 2, 3>>)
THEOREM R!lab(2, 3, 1)
  BY DEF R
====
