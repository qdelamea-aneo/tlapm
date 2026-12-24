---- MODULE tquant_aaelim_implication_converse_stest ----
(* AAElim must not instantiate a formula \AA x : F that is the antecedent
   of a usable implication.  The lemma is valid (it is an instance).  The
   theorem is false: v = 0 always and y = 1 always. *)
EXTENDS TLAPS
VARIABLES y, v

LEMMA L == (\AA x : [](x = y)) => [](v = y)
BY AAElim

THEOREM [](v = y)
BY L, AAElim
====
