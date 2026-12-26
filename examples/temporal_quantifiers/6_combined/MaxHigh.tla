-------------------------------- MODULE MaxHigh --------------------------------
(* The same maximum server, as a designer would specify it.                    *)
(*                                                                             *)
(* The server keeps the set of all numbers received.  One request is three     *)
(* steps: the client asks, the server stores the number, the server answers    *)
(* with a greatest element of the set.  Only x and turn are visible.           *)
EXTENDS Integers
CONSTANT Num
VARIABLES x, turn,            \* visible
          seen,               \* internal: the numbers stored so far (and 0)
          stored              \* internal: has the current number been stored?

Init == x = 0 /\ turn = "client" /\ seen = {0} /\ stored = FALSE

Ask    == /\ turn = "client" /\ x' \in Num /\ turn' = "server"
          /\ UNCHANGED <<seen, stored>>
Store  == /\ turn = "server" /\ ~stored
          /\ seen' = seen \cup {x} /\ stored' = TRUE
          /\ UNCHANGED <<x, turn>>
Answer == /\ turn = "server" /\ stored
          /\ x' \in seen /\ (\A n \in seen : n =< x')
          /\ turn' = "client" /\ stored' = FALSE /\ UNCHANGED seen

Next == Ask \/ Store \/ Answer
Spec == Init /\ [][Next]_<<x, turn, seen, stored>>
================================================================================
