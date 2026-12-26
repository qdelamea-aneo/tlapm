---- MODULE tuple_declaration_pick_test ----
EXTENDS Integers, TLAPS
(* Not supported: an error that says so. *)
THEOREM TRUE
<1> PICK <<c, d>> \in {1} \X {2} : c = 1
  OBVIOUS
<1> QED OBVIOUS
====
result: 3
stderr: A declaration of a tuple is not supported in PICK
