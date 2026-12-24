---- MODULE InstTimeC ----
(* A constant module for the instance_time_*_stest.tla and the
   define_instance_*_stest.tla tests.  Its theorems are valid. *)
CONSTANTS c, d
THEOREM L == ASSUME ASSUME c = 1 PROVE d = 1 PROVE (c = 1 => d = 1)  OBVIOUS
THEOREM L2 == ASSUME ASSUME c = 1 PROVE d = 1, c = 1 PROVE d = 1  OBVIOUS
THEOREM L3 == (c = 1) => (c = 1) OBVIOUS
THEOREM D3 == ASSUME ASSUME ASSUME c = 1 PROVE d = 1 PROVE d = 2
              PROVE (c = 1 => d = 1) => d = 2  OBVIOUS
THEOREM D4 == ASSUME ASSUME ASSUME ASSUME c = 1 PROVE FALSE PROVE d = 1 PROVE d = 2
              PROVE (~(c = 1) => d = 1) => d = 2  OBVIOUS
THEOREM Two == ASSUME ASSUME c = 1, d = 1 PROVE FALSE PROVE ~(c = 1 /\ d = 1)  OBVIOUS
THEOREM Mix == ASSUME d = 1, ASSUME c = 1 PROVE FALSE PROVE ~(c = 1)  OBVIOUS
THEOREM Par == ASSUME NEW e, ASSUME c = e PROVE FALSE PROVE ~(c = e)  OBVIOUS
P == c = 1
Q(z) == z = c
R == d = 1
====
