---- MODULE instance_parameter_theorem_level_stest ----
(* T holds for a constant c, and not for the variable y.  SANY refuses this
   argument. *)
EXTENDS TLAPS
---- MODULE M ----
CONSTANT c
VARIABLE x
THEOREM T == c' = c
  PROOF OMITTED
====
---- MODULE Nests ----
VARIABLE v
J(b) == INSTANCE M WITH c <- b, x <- v
====
VARIABLE y
I(a) == INSTANCE Nests WITH v <- a
THEOREM y' = y
  BY I(y)!J(y)!T
====
sany-rejects: The level of argument 2 exceeds the maximum level allowed
