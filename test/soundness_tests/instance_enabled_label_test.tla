---- MODULE instance_enabled_label_test ----
(* A label inside an instantiated ENABLED.  I!Lb!lab names the argument of
   ENABLED, the action y' # y /\ y = 0.  Wrong is false for a step from y = 0
   to y = 1.  The argument of an instantiated ENABLED is rewritten, and the
   name was resolved to the rewritten form, with a universal quantifier for
   the primed variable: Wrong was proved.  The name is refused now.  With
   SANY the name is resolved by SANY and the proof fails. *)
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
parser: tlapm
result: 3
stderr: The label lab names a part of the argument of ENABLED
