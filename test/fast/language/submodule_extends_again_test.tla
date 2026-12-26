---- MODULE submodule_extends_again_test ----
(* K extends a module that is extended here too. *)
EXTENDS Naturals, TLAPS
---- MODULE K ----
EXTENDS Naturals, TLAPS
CONSTANT d
F == d + 1
====
I == INSTANCE K WITH d <- 0
THEOREM I!F = 1 /\ I!Nat = Nat
  BY DEF I!F
====
nostderr: status:failed
