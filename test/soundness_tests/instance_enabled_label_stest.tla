---- MODULE instance_enabled_label_stest ----
(* A label inside an instantiated ENABLED.  I!Lb!lab names the argument of
   ENABLED, the action y' # y /\ y = 0.  Wrong is false for a step from y = 0
   to y = 1. *)
EXTENDS TLAPS

---- MODULE M ----
VARIABLE x
Lb == ENABLED (lab :: (x' # x /\ x = 0))
====

VARIABLE y
I == INSTANCE M WITH x <- y

THEOREM Wrong == ~ I!Lb!lab
OBVIOUS
====
