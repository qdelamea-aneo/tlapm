---- MODULE instance_time_nested_hyp_have_stest ----
(* The imported theorem cited after HAVE.  The theorem is false: x = 1
   in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
<1>1. HAVE x = 1
<1> QED BY <1>1, I!L, PTL
====
sany-rejects: Non-constant TAKE, WITNESS, or HAVE for temporal goal.
