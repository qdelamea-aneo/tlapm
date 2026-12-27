---- MODULE instance_submodule_proof_test ----
(* The instantiated module contains a submodule with a proof.  Submodules and
   proofs are not instantiated: the substitution for c is not applied to
   them. *)
EXTENDS TLAPS
---- MODULE A ----
F == 1
CONSTANT c
---- MODULE T ----
THEOREM F = 1
  BY DEF F
====
G == <<c, F>>
====
I == INSTANCE A WITH c <- 5
THEOREM I!G = <<5, 1>>
  BY DEF I!G, I!F
====
nostderr: status:failed
