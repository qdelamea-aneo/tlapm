---- MODULE InstTimeVar ----
(* A module with a variable and a constant, for the
   instance_time_*_stest.tla tests.  Its theorem is valid. *)
CONSTANT n
VARIABLE v
THEOREM RigidN == ASSUME ASSUME n = 0 PROVE v = 0 PROVE n = 0 => v = 0
OBVIOUS
====
