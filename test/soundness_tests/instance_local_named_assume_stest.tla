---- MODULE instance_local_named_assume_stest ----
(* As instance_local_assume_name_stest, for a submodule that extends N, and the
   name I!H. *)
EXTENDS TLAPS
---- MODULE A ----
ASSUME H == 0 = 0
====
---- MODULE B ----
CONSTANT c
ASSUME H == c = 1
====
---- MODULE N ----
LOCAL I == INSTANCE B WITH c <- 0
====
I == INSTANCE A
---- MODULE Q ----
EXTENDS N
THEOREM ~ I!H
  BY DEF I!H
====
====
