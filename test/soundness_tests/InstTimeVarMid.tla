---- MODULE InstTimeVarMid ----
(* A module with variables that instantiates the constant module
   InstTimeD for a variable, for the instance_time_*_stest.tla tests. *)
VARIABLES x, y
I == INSTANCE InstTimeD WITH c <- x
====
