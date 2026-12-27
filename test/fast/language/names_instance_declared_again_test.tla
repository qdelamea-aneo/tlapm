---- MODULE names_instance_declared_again_test ----
(* S declares the constant of the enclosing module again, so it is not a
   parameter of S. *)
EXTENDS TLAPS
CONSTANT c
---- MODULE S ----
CONSTANT c
D == <<c>>
====
J == INSTANCE S WITH c <- 3
THEOREM J!D = <<3>>
  BY DEF J!D
====
result: 3
stderr: (not declared in the module S|Identifier 'c' is not a legal target)
nostderr: status:proved
