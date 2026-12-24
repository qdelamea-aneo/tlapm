---- MODULE InstTimeC ----
(* A constant module for the instance_time_*_stest.tla and the
   define_instance_*_stest.tla tests.  Its theorems are valid. *)
CONSTANTS c, d
THEOREM L == ASSUME ASSUME c = 1 PROVE d = 1 PROVE (c = 1 => d = 1)  OBVIOUS
THEOREM L2 == ASSUME ASSUME c = 1 PROVE d = 1, c = 1 PROVE d = 1  OBVIOUS
THEOREM L3 == (c = 1) => (c = 1) OBVIOUS
P == c = 1
Q(z) == z = c
R == d = 1
====
