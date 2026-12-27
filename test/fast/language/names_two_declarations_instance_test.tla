---- MODULE names_two_declarations_instance_test ----
(* U has two constants c, and the instance could replace only one of them. *)
EXTENDS TLAPS
---- MODULE U ----
EXTENDS NamesConstant, NamesConstantToo
====
I == INSTANCE U WITH c <- 5
THEOREM I!P = <<5>>
  BY DEF I!P
====
result: 3
stderr: extends two modules that declare c
nostderr: status:proved
