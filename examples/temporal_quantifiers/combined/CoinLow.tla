-------------------------------- MODULE CoinLow --------------------------------
(* A coin toss, as an observer sees it: the coin is tossed, one of its sides   *)
(* is shown, the coin is taken back.  Nothing is hidden, and nothing is        *)
(* decided before the side is shown.                                           *)
CONSTANT Side                 \* the sides of the coin
VARIABLE x                    \* "ready", "tossed", or the side that is shown

Init == x = "ready"

Toss == x = "ready"  /\ x' = "tossed"
Show == x = "tossed" /\ x' \in Side
Take == x \in Side   /\ x' = "ready"

Next == Toss \/ Show \/ Take
Spec == Init /\ [][Next]_x
================================================================================
