---- MODULE names_instance_shared_parameter_test ----
(* U and this module extend NamesAssume, and the instance replaces its
   constant.  What this module says about the constant does not matter, and the
   theorems of the instance assume what NamesAssume assumes. *)
EXTENDS NamesAssume, TLAPS
F == <<c>>
THEOREM F = <<c>>
  BY DEF F
---- MODULE U ----
EXTENDS NamesAssume
G == <<c, 1>>
THEOREM T == c > 0
  BY Positive
====
I == INSTANCE U WITH c <- 5
THEOREM I!G = <<5, 1>>
  BY DEF I!G
THEOREM 5 > 0
  BY I!T
J(e) == INSTANCE U WITH c <- e
THEOREM J(7)!G = <<7, 1>>
  BY DEF J!G
====
nostderr: status:failed
