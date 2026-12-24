---- MODULE instance_time_nested_hyp_stest ----
(* The theorem is false: take x = 1 in the first state and x = 0 in all
   later states.

   InstTimeD!L is ASSUME (ASSUME c = 1 PROVE FALSE) PROVE ~(c = 1), for
   a constant c.  In InstTimeD the hypothesis c = 1 is constant, so it
   holds always if it holds now.  I!L is the instance for the variable x,
   which is legal because InstTimeD is a constant module; x = 1 may hold
   now and not later.

   The time of the hypothesis c = 1 was copied by INSTANCE, and PTL read
   I!L as ([](x = 1) => FALSE) => ~(x = 1).  The hypothesis is the
   hypothesis of a hypothesis, so this is stronger than I!L. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
  BY I!L, PTL
====
