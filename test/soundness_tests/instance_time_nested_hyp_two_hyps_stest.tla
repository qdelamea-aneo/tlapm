---- MODULE instance_time_nested_hyp_two_hyps_stest ----
(* The nested ASSUME has two hypotheses.  The theorem is false: x = 1
   and y = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeC WITH c <- x, d <- y
THEOREM (x = 1 /\ y = 1) => <>([](x = 1) /\ [](y = 1))
  BY I!Two, PTL
====
