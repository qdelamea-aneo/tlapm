------------------------------- MODULE TicketTLC -------------------------------
(* TLC check of the refinement of TicketRefine, with 5 tickets.                *)
EXTENDS TicketLow
CONSTANT Tick
Small == 0..6
VARIABLES h, p
High == INSTANCE TicketHigh WITH used <- h,
          next <- IF x # -1 THEN -1 ELSE IF p > last THEN p ELSE last + 1
PrintP == x = Empty /\ x' \in Tick /\ x' > last /\ last' = x'
InitA == Init /\ h = {} /\ p \in Tick
NextA == \/ PrintP /\ h' = h \cup {x'} /\ x' = p /\ p' \in Tick
         \/ Take /\ h' = h /\ p' = p
SpecA == InitA /\ [][NextA]_<<x, last, h, p>>
Refines == High!Spec
================================================================================
