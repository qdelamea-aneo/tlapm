----------------------------- MODULE QuizAnnonce -----------------------------
(* Specification 3 : le nombre suivant est choisi des que le tableau est      *)
(* efface.  La variable cachee secret est ce nombre ; elle vaut 0 pendant     *)
(* l'affichage.                                                               *)
EXTENDS Integers
VARIABLES x, secret
Init  == x = 0 /\ secret \in Nat \ {0}
Show  == x = 0 /\ x' = secret /\ secret' = 0
Clear == x # 0 /\ x' = 0 /\ secret' \in Nat \ {0}
Next  == Show \/ Clear
Spec  == Init /\ [][Next]_<<x, secret>>
==============================================================================
