---- MODULE tquant_aaelim_implication_negation_stest ----
(* AAElim must not read ~(B => \AA x : F), or B => ~\AA x : F, as a fact
   \AA x : F.  The theorem is false: y = 0 always and v = 1 always; then
   the assumptions hold (x need not always equal y). *)
EXTENDS TLAPS
VARIABLES y, v

THEOREM ASSUME [](y = 0),
               [](y = 0) => ~\AA x : [](x = y)
        PROVE  [](v = y)
BY AAElim
====
