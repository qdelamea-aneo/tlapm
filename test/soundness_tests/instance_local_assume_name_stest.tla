---- MODULE instance_local_assume_name_stest ----
(* The assumption H of B is not visible here, because N has a LOCAL instance of
   B.  So H is 0 = 0. *)
EXTENDS TLAPS
---- MODULE B ----
CONSTANT c
ASSUME H == c = 1
====
---- MODULE N ----
LOCAL INSTANCE B WITH c <- 0
====
ASSUME H == 0 = 0
INSTANCE N
THEOREM ~ H
  BY DEF H
====
