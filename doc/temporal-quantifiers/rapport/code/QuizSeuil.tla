------------------------------ MODULE QuizSeuil ------------------------------
(* Specification 1 : les nombres affiches augmentent.  La variable cachee    *)
(* seuil est le plus petit nombre encore permis.                              *)
EXTENDS Integers
VARIABLES x, seuil
Init  == x = 0 /\ seuil = 1
Show  == x = 0 /\ x' \in Nat /\ x' >= seuil /\ seuil' = x' + 1
Clear == x # 0 /\ x' = 0 /\ seuil' = seuil
Next  == Show \/ Clear
Spec  == Init /\ [][Next]_<<x, seuil>>
==============================================================================
