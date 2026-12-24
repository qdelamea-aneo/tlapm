---- MODULE instance_time_nested_hyp_parametrised_stest ----
(* Like instance_time_nested_hyp_two_params_stest, with a parametrised
   instance.  The theorem is false: x = 1 and y = 0 in the first state,
   x = 0 and y = 0 in all later states. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I(a, b) == INSTANCE InstTimeC WITH c <- a, d <- b
THEOREM x = 1 => (y = 1 \/ <>[](x = 1))
  BY I(x, y)!L, PTL
====
