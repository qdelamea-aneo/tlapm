----------------------------- MODULE QuizMemoire -----------------------------
(* Specification 2 : un nombre n'est jamais affiche deux fois.  La variable   *)
(* cachee shown est l'ensemble des nombres deja affiches.                     *)
EXTENDS Integers
VARIABLES x, shown
Init  == x = 0 /\ shown = {}
Show  == /\ x = 0 /\ x' \in Nat \ {0} /\ x' \notin shown
         /\ shown' = shown \cup {x'}
Clear == x # 0 /\ x' = 0 /\ shown' = shown
Next  == Show \/ Clear
Spec  == Init /\ [][Next]_<<x, shown>>
==============================================================================
