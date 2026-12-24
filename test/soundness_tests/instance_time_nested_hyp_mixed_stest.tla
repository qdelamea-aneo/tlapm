---- MODULE instance_time_nested_hyp_mixed_stest ----
(* A hypothesis that is a formula next to one that is an ASSUME.  The
   theorem is false: y = 1 always, x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeC WITH c <- x, d <- y
THEOREM [](y = 1) => ((x = 1) => <>[](x = 1))
  BY I!Mix, PTL
====
