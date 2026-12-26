------------------------------- MODULE Queue --------------------------------
(* A channel from `in' to `out': the values that were sent and not yet      *)
(* delivered are kept in q (internal).  Delivered values are forgotten.     *)
EXTENDS Naturals, Sequences
CONSTANTS Data, none
VARIABLES in, out, q
vars == <<in, out, q>>

Init    == in = none /\ out = none /\ q = <<>>
Send    == /\ in' \in Data
           /\ q' = Append(q, in')
           /\ out' = out
Deliver == /\ q # <<>>
           /\ out' = Head(q)
           /\ q' = Tail(q)
           /\ in' = in
Next == Send \/ Deliver
En   == ENABLED <<Deliver>>_vars
Fair == WF_vars(Deliver)
Spec == Init /\ [][Next]_vars /\ Fair
=============================================================================
