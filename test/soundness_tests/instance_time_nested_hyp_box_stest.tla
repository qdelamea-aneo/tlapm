---- MODULE instance_time_nested_hyp_box_stest ----
(* Like instance_time_nested_hyp_stest, with the false statement in the
   form of a sequent.  Counter-model: x = 1 at the even states and x = 0
   at the odd ones.  Then x = 1 is always followed by a state with
   x # 1, and x = 1 holds in the first state. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x
THEOREM ASSUME [](x = 1 => <>(~(x = 1))) PROVE ~(x = 1)
  BY I!L, PTL
====
