------------------------------- MODULE TicketLow -------------------------------
(* A ticket dispenser, as it is implemented.                                   *)
(*                                                                             *)
(* x is the ticket on display, or Empty.  The number of a ticket is drawn at   *)
(* the moment it is printed; it is greater than the last one printed, which    *)
(* the dispenser remembers in the internal variable last.                      *)
EXTENDS Integers
Empty == -1
VARIABLES x,                  \* visible
          last                \* internal: the last ticket printed, -1 if none

Init == x = Empty /\ last = -1

Print == x = Empty /\ x' \in Nat /\ x' > last /\ last' = x'
Take  == x # Empty /\ x' = Empty /\ last' = last

Next == Print \/ Take
Spec == Init /\ [][Next]_<<x, last>>
================================================================================
