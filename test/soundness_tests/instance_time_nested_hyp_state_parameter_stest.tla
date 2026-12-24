---- MODULE instance_time_nested_hyp_state_parameter_stest ----
(* A parametrised instance used for a state parameter.  The theorem is
   false: s = 1 in the first state, then s = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
Q(v) == INSTANCE InstTimeD WITH c <- v
THEOREM ASSUME NEW STATE s PROVE (s = 1) => <>[](s = 1)
  BY Q(s)!L, PTL
====
