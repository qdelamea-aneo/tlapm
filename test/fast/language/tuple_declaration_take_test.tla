---- MODULE tuple_declaration_take_test ----
EXTENDS Integers, TLAPS
CONSTANTS S
(* Not supported: an error that says so. *)
THEOREM \A <<c, d>> \in S : c = c
<1> TAKE <<c, d>> \in S
<1> QED OBVIOUS
====
result: 3
stderr: A declaration of a tuple is not supported in TAKE
