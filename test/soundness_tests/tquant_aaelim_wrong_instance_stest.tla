---- MODULE tquant_aaelim_wrong_instance_stest ----
(* The goal is not an instance of the body of the \AA formula.
   The theorem is false: take a behavior in which v is not always 0. *)
EXTENDS TLAPS
VARIABLES v, w

THEOREM ASSUME \AA x : [](x = x) PROVE [](v = 0)
BY AAElim
====
