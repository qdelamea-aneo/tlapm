---- MODULE InstTimeRules ----
(* A constant module for the instance_time_*_test.tla tests. *)
EXTENDS Integers
CONSTANTS a, b
P == a = 1
Q(z) == z = b
THEOREM MP == ASSUME ASSUME a = 1 PROVE b = 1 PROVE a = 1 => b = 1
OBVIOUS
THEOREM Contra == ASSUME ASSUME a = 1 PROVE b = 1 PROVE ~(b = 1) => ~(a = 1)
OBVIOUS
THEOREM Direct == ASSUME a = 1, a = 1 => b = 1 PROVE b = 1
OBVIOUS
THEOREM AddZero == ASSUME a \in Nat PROVE a + 0 = a
OBVIOUS
====
