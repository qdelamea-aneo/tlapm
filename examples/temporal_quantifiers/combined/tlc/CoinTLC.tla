-------------------------------- MODULE CoinTLC --------------------------------
(* TLC check of the refinement of CoinRefine.                                  *)
EXTENDS CoinLow, Integers
VARIABLES p, s
High == INSTANCE CoinHigh WITH coin <- IF x = "tossed" /\ s = 0 THEN p ELSE "none"
InitA == Init /\ p \in Side /\ s = 0
NextA == \/ s = 0 /\ Toss /\ p' = p /\ s' = 1
         \/ s = 0 /\ Show /\ x' = p /\ p' \in Side /\ s' = 0
         \/ s = 0 /\ Take /\ p' = p /\ s' = 0
         \/ s # 0 /\ UNCHANGED <<x, p>> /\ s' = s - 1
SpecA == InitA /\ [][NextA]_<<x, p, s>>
Refines == High!Spec
================================================================================
