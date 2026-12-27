---- MODULE names_instance_defined_assumption_stest ----
(* J!One is not the assumption One: J!IsOne is 2 = 1. *)
EXTENDS NamesAssumeDefined, TLAPS
J == INSTANCE NamesAssumeDefined WITH c <- 2
THEOREM 2 = 1
  BY J!V, One DEF IsOne
====
