---- MODULE tquant_aaelim_implication_nested_stest ----
(* AAElim must not use an implication B => \AA x : F that is itself the
   antecedent of a usable implication, even if B is available.
   The theorem is false: y = 0 always and v = 1 always; then both
   assumptions hold. *)
EXTENDS TLAPS
VARIABLES y, v

THEOREM ASSUME [](y = 0),
               ([](y = 0) => \AA x : [](x = y)) => [](y = 0)
        PROVE  [](v = y)
BY AAElim
====
