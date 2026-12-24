---- MODULE InstTimeMid ----
(* A constant module that instantiates the constant module InstTimeD,
   for the instance_time_*_stest.tla tests.  Its theorem is valid. *)
CONSTANTS e
I == INSTANCE InstTimeD WITH c <- e
THEOREM ML == ASSUME ASSUME e = 1 PROVE FALSE PROVE ~(e = 1)  OBVIOUS
====
