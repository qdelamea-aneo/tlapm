---- MODULE instance_time_nested_hyp_action_stest ----
(* An action substituted for the constant.  The theorem is false: take a
   behavior whose second state has x = 1 and no other. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x'
THEOREM (x' = 1) => <>[](x' = 1)
  BY I!L, PTL
====
sany-rejects: [] followed by action not of form [A]_v
