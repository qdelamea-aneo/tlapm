---- MODULE instance_time_nested_hyp_depth4_stest ----
(* Like instance_time_nested_hyp_depth3_stest, with four levels of
   ASSUME.  The theorem is false: x = 1 and y = 0 in the first state,
   x = 0 and y = 2 in all later states. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeC WITH c <- x, d <- y
THEOREM []([]([]([](x = 1) => FALSE) => y = 1) => y = 2)
        => ((~(x = 1) => y = 1) => y = 2)
  BY I!D4, PTL
====
