---- MODULE instance_time_nested_hyp_use_stest ----
(* A LOCAL instance, and the imported theorem made usable by USE.  The
   theorem is false: x = 1 in the first state, then x = 0. *)
EXTENDS TLAPS, Integers
VARIABLES x, y
LOCAL I == INSTANCE InstTimeD WITH c <- x
THEOREM (x = 1) => <>[](x = 1)
<1> USE I!L
<1> QED BY PTL
====
