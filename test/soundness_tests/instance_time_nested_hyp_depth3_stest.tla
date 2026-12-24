---- MODULE instance_time_nested_hyp_depth3_stest ----
(* The theorem is false: x = 0 and y = 0 in the first state, x = 1 and
   y = 2 in all later states.

   InstTimeC!D3 has three levels of ASSUME.  The sequent
   ASSUME c = 1 PROVE d = 1 at the second level is constant in InstTimeC,
   and kept the time "always" for x and y: the theorem below is I!D3 with
   a box in front of each fact that was constant. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeC WITH c <- x, d <- y
THEOREM []([]([](x = 1) => y = 1) => y = 2) => ((x = 1 => y = 1) => y = 2)
  BY I!D3, PTL
====
