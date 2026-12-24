---- MODULE let_instance_constness_stest ----
(* The definition I!P is made by an INSTANCE in a LET; it is x = 1, which
   may hold now and not later.  The theorem is false: x = 1 in the first
   state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
J0 == INSTANCE InstTimeC WITH c <- 1, d <- 1
THEOREM x = 1 => [](x = 1)
<1>1. ASSUME LET I == INSTANCE InstTimeC WITH c <- x, d <- y IN I!P
      PROVE  [](LET I == INSTANCE InstTimeC WITH c <- x, d <- y IN I!P)
  BY <1>1, PTL
<1> QED BY <1>1
====
