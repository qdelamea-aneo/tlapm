---- MODULE NestedInner ----
(* Auxiliary module of NestedInstance_test: a variable x that is flipped
   forever, and a second variable q that never changes. *)
VARIABLES x, q
Flip == x' = ~x /\ q' = q
En == ENABLED <<Flip>>_<<x, q>>
Fair == x \in BOOLEAN /\ q = FALSE /\ [][Flip]_<<x, q>> /\ WF_<<x, q>>(Flip)
====
