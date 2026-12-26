------------------------------- MODULE CoinHigh -------------------------------
(* The same coin toss, with the coin: it lands on one side while it is hidden  *)
(* under the hand; showing it later reveals a side already determined.         *)
CONSTANT Side
VARIABLES x,                  \* visible
          coin                \* internal: the side it landed on, or "none"

Init == x = "ready" /\ coin = "none"

Toss == x = "ready"  /\ x' = "tossed" /\ coin' = coin
Land == x = "tossed" /\ coin = "none" /\ coin' \in Side /\ x' = x
Show == x = "tossed" /\ coin \in Side /\ x' = coin /\ coin' = "none"
Take == x \in Side   /\ x' = "ready"  /\ coin' = coin

Next == Toss \/ Land \/ Show \/ Take
Spec == Init /\ [][Next]_<<x, coin>>
================================================================================
