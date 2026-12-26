-------------------------------- MODULE MaxLow --------------------------------
(* A maximum server, as it is implemented.                                     *)
(*                                                                             *)
(* The client writes a number in x and sets turn to "server"; the server       *)
(* overwrites x with the greatest number received so far and gives the turn    *)
(* back.  One request is two steps: Ask, Answer.  The server remembers one     *)
(* number, m, which is not visible.                                            *)
EXTENDS Integers
CONSTANT Num                  \* the numbers a client may send
VARIABLES x, turn,            \* visible
          m                   \* internal: the greatest number received so far

Init == x = 0 /\ turn = "client" /\ m = 0

Ask    == turn = "client" /\ x' \in Num /\ turn' = "server" /\ m' = m
Answer == /\ turn = "server" /\ turn' = "client"
          /\ m' = IF x > m THEN x ELSE m
          /\ x' = m'

Next == Ask \/ Answer
Spec == Init /\ [][Next]_<<x, turn, m>>
================================================================================
