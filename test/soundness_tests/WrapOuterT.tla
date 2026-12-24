---- MODULE WrapOuterT ----
(* Auxiliary module of the tests *wrapper*_stest.tla: a third level of
   INSTANCE above WrapMidT. *)
EXTENDS TLAPS
VARIABLE x
M == INSTANCE WrapMidT
====
