------------------------------- MODULE QuizPret -------------------------------
(* Specification 4 : avant chaque affichage, un pas interne prepare le        *)
(* tableau.  La variable cachee pret est vraie quand le tableau est vide et   *)
(* prepare.                                                                   *)
EXTENDS Integers
VARIABLES x, pret
Init    == x = 0 /\ pret = FALSE
Prepare == x = 0 /\ pret = FALSE /\ pret' = TRUE /\ x' = x
Show    == x = 0 /\ pret = TRUE /\ x' \in Nat \ {0} /\ pret' = FALSE
Clear   == x # 0 /\ x' = 0 /\ pret' = FALSE
Next    == Prepare \/ Show \/ Clear
Spec    == Init /\ [][Next]_<<x, pret>>
===============================================================================
