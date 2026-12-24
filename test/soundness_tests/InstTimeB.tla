---- MODULE InstTimeB ----
(* A constant module for the instance_time_*_stest.tla tests.  Its
   theorem is valid. *)
CONSTANTS c
THEOREM L == ASSUME ASSUME c = TRUE PROVE FALSE PROVE ~(c = TRUE)  OBVIOUS
====
