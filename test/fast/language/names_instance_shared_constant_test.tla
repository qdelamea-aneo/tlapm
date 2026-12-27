---- MODULE names_instance_shared_constant_test ----
(* U and this module extend NamesConstant, so its c is one constant.  For an
   instance of U it is a parameter nevertheless. *)
EXTENDS NamesConstant, TLAPS
---- MODULE U ----
EXTENDS NamesConstant
G == <<P, c, 1>>
====
I == INSTANCE U WITH c <- 5
THEOREM I!G = <<<<5>>, 5, 1>> /\ I!P = <<5>>
  BY DEF I!G, I!P
J == INSTANCE U
THEOREM J!G = <<P, c, 1>>
  BY DEF J!G, J!P, P
---- MODULE W ----
(* Here c is the constant of NamesConstantToo, also for the instance. *)
EXTENDS NamesConstantToo
K == INSTANCE U
THEOREM K!G = <<<<c>>, c, 1>>
  BY DEF K!G, K!P
====
====
nostderr: status:failed
