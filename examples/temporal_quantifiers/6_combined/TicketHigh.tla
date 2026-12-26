------------------------------- MODULE TicketHigh -------------------------------
(* The same dispenser, as its designer would specify it.  Two internal         *)
(* variables carry the requirement that no ticket is printed twice:            *)
(*   used    the set of the tickets printed so far;                            *)
(*   next    the ticket that will be printed next.  It is drawn as soon as the *)
(*           display is free, and must be a ticket that was never printed.     *)
EXTENDS Integers
Empty == -1
VARIABLES x,                  \* visible
          used, next          \* internal

Init == x = Empty /\ used = {} /\ next \in Nat

Print == /\ x = Empty /\ x' = next
         /\ used' = used \cup {next} /\ next' = Empty
Take  == /\ x # Empty /\ x' = Empty
         /\ next' \in Nat \ used /\ used' = used

Next == Print \/ Take
Spec == Init /\ [][Next]_<<x, used, next>>
================================================================================
