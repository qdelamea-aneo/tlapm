---- MODULE tquant_aaelim_consequent_stest ----
(* The body of the \AA formula is an implication.  The goal is an instance
   of its right-hand side only, which is not an instance of the body.
   The theorem is false: the assumption \AA b : [](b = 0) => [](b = 0)
   is true for every behavior, and [](v = 0) fails when v is 1. *)
EXTENDS TLAPS
VARIABLE y

THEOREM ASSUME NEW VARIABLE v, \AA b : [](b = 0) => [](b = 0)
        PROVE  [](v = 0)
BY AAElim
====
