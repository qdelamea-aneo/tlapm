---- MODULE InstTimeMid2 ----
(* A constant module that instantiates the constant module InstTimeC,
   for the define_instance_*_stest.tla tests. *)
CONSTANTS e
I == INSTANCE InstTimeC WITH c <- e, d <- e
====
