------------------------------- MODULE QuizHigh -------------------------------
(* The same quiz, as the players understand it.                                *)
(*                                                                             *)
(* While the board is blank, the host chooses a secret number: this step is    *)
(* internal.  Then the host shows it.  A number is never shown twice.          *)
EXTENDS Integers
VARIABLES x,                  \* visible: the number on the board, 0 if it is blank
          shown,              \* internal: all the numbers shown so far
          secret              \* internal: the number chosen, 0 if there is none

Init   == x = 0 /\ shown = {} /\ secret = 0
Choose == /\ x = 0 /\ secret = 0 /\ secret' \in Nat \ {0}
          /\ UNCHANGED <<x, shown>>
Show   == /\ x = 0 /\ secret # 0 /\ secret \notin shown
          /\ x' = secret /\ shown' = shown \cup {secret} /\ secret' = 0
Clear  == x # 0 /\ x' = 0 /\ UNCHANGED <<shown, secret>>
Next   == Choose \/ Show \/ Clear
Spec   == Init /\ [][Next]_<<x, shown, secret>>
================================================================================
