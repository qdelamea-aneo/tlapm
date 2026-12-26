---- MODULE submodule_declares_again_test ----
(* SANY warns that A and x are declared twice, but accepts this. *)
EXTENDS TLAPS
CONSTANT A
VARIABLE x
---- MODULE Inner ----
CONSTANTS A, c
VARIABLE x
D == <<A, c, x>>
THEOREM T == D = <<A, c, x>>
  BY DEF D
====
I == INSTANCE Inner WITH c <- 0
THEOREM I!D = <<A, 0, x>>
  BY I!T
====
nostderr: status:failed
