---- MODULE names_two_declarations_let_instance_test ----
(* NamesConstantTwice has two constants c, and the instance could replace only
   one of them. *)
EXTENDS TLAPS
D == LET I == INSTANCE NamesConstantTwice WITH c <- 5 IN I!PToo
THEOREM D = <<5, 1>>
  BY DEF D
====
result: 3
stderr: extends two modules that declare c
nostderr: status:proved
