-------------------------------- MODULE Log ---------------------------------
(* The same channel, specified with the log of all values ever sent and the *)
(* number pos of values delivered (both internal).                          *)
EXTENDS Naturals, Sequences
CONSTANTS Data, none
VARIABLES in, out, log, pos
vars == <<in, out, log, pos>>

Init    == in = none /\ out = none /\ log = <<>> /\ pos = 0
Send    == /\ in' \in Data
           /\ log' = Append(log, in')
           /\ UNCHANGED <<out, pos>>
Deliver == /\ pos < Len(log)
           /\ pos' = pos + 1
           /\ out' = log[pos + 1]
           /\ UNCHANGED <<in, log>>
Next == Send \/ Deliver
En   == ENABLED <<Deliver>>_vars
Fair == WF_vars(Deliver)
Spec == Init /\ [][Next]_vars /\ Fair
=============================================================================
