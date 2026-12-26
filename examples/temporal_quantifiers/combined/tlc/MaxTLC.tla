-------------------------------- MODULE MaxTLC --------------------------------
(* TLC check of the refinement of MaxRefine, h and s being written as in the   *)
(* papers: extra variables of the implementation.                              *)
EXTENDS MaxLow
VARIABLES h, s
storedBar == turn = "server" /\ s = 0
seenBar   == IF storedBar THEN h \cup {x} ELSE h
High == INSTANCE MaxHigh WITH seen <- seenBar, stored <- storedBar
InitA == Init /\ h = {0} /\ s = 0
NextA == \/ s = 0 /\ Next /\ h' = (IF turn = "server" THEN h \cup {x} ELSE h)
                 /\ s' = (IF turn' = "server" THEN 1 ELSE 0)
         \/ s # 0 /\ UNCHANGED <<x, turn, m, h>> /\ s' = s - 1
SpecA == InitA /\ [][NextA]_<<x, turn, m, h, s>>
Refines == High!Spec
================================================================================
