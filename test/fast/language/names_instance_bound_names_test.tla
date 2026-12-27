---- MODULE names_instance_bound_names_test ----
(* The definitions before U have bound names, which are not units of this
   module.  T is proved without assumptions, and so is J!T. *)
EXTENDS NamesConstant, FiniteSets, Naturals, TLAPS
Three(a, b, d) == <<c, a, b, d>>
THEOREM IsFiniteSet(1..c)
  OMITTED
Same(a, b) == a = b
---- MODULE U ----
EXTENDS NamesConstant
D == Three(1, 2, 3)
E == c
THEOREM T == E = c
  BY DEF E
====
J == INSTANCE U WITH c <- 5
THEOREM J!E = 5
  BY J!T
THEOREM J!D = <<5, 1, 2, 3>>
  BY DEF J!D
====
nostderr: status:failed
