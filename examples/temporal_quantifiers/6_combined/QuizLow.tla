-------------------------------- MODULE QuizLow --------------------------------
(* A quiz shows secret numbers on a board, as it is implemented.               *)
(*                                                                             *)
(* The number is chosen when it is shown.  It is greater than all the numbers  *)
(* shown before, hence it is new; for this, only the last number is kept.      *)
EXTENDS Integers
VARIABLES x,                  \* visible: the number on the board, 0 if it is blank
          last                \* internal: the last number shown, 0 at the beginning

Init  == x = 0 /\ last = 0
Show  == x = 0 /\ x' \in Nat /\ x' > last /\ last' = x'
Clear == x # 0 /\ x' = 0 /\ last' = last
Next  == Show \/ Clear
Spec  == Init /\ [][Next]_<<x, last>>
================================================================================
