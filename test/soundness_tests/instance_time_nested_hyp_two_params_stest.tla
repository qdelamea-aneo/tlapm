---- MODULE instance_time_nested_hyp_two_params_stest ----
(* The theorem is false: x = 1 and y = 0 in the first state, x = 0 and
   y = 0 in all later states.

   InstTimeC!L is ASSUME (ASSUME c = 1 PROVE d = 1) PROVE c = 1 => d = 1.
   Its instance was read as ([](x = 1) => y = 1) => (x = 1 => y = 1). *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeC WITH c <- x, d <- y
THEOREM x = 1 => (y = 1 \/ <>[](x = 1))
  BY I!L, PTL
====
