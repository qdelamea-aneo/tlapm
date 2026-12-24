---- MODULE InstTimeD ----
(* A constant module for the instance_time_*_stest.tla tests.  Its
   theorems are valid.  Each has an assumption that is itself an ASSUME /
   PROVE whose hypothesis is constant here, and stops being so when a
   state function is substituted for c. *)
CONSTANTS c
THEOREM L == ASSUME ASSUME c = 1 PROVE FALSE PROVE ~(c = 1)  OBVIOUS
THEOREM N == ASSUME ASSUME c = 1 PROVE c = 2 PROVE ~(c = 1)  OBVIOUS
====
