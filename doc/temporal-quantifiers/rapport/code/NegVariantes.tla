---------------------------- MODULE NegVariantes ----------------------------
(* Controles negatifs : chaque theoreme est FAUX et tlapm le refuse.          *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)   == INSTANCE QuizLow
Mem(shown)  == INSTANCE QuizMemoire
Ann(secret) == INSTANCE QuizAnnonce
Pret(pret)  == INSTANCE QuizPret

(* Chapitre 4, sans historique : shown calcule a partir de last.              *)
THEOREM SansHistorique ==
  ASSUME NEW VARIABLE last, x \in Nat, last \in Nat, Low(last)!Show
  PROVE  Mem(1..last)!Next
BY DEF Low!Show, Mem!Next, Mem!Show, Mem!Clear

(* Chapitre 5, sans prophetie : secret calcule a partir de last.              *)
THEOREM SansProphetie ==
  ASSUME NEW VARIABLE last, x \in Nat, last \in Nat, Low(last)!Show
  PROVE  Ann(IF x = 0 THEN last + 1 ELSE 0)!Next
BY DEF Low!Show, Ann!Next, Ann!Show, Ann!Clear

(* Chapitre 5, trop peu de predictions : QuizLow peut afficher 10.            *)
P == INSTANCE AuxProphecy WITH
       Values <- 1..9,
       Uses   <- LAMBDA u, w : w # 0,
       Good   <- LAMBDA i, u, w : w = i
THEOREM TropPeu ==
  ASSUME NEW VARIABLE last, last \in Nat, Low(last)!Show
  PROVE  P!PossibleNext(x)
BY DEF Low!Show, P!PossibleNext

(* Chapitre 6, sans pas insere : pret serait vrai des que le tableau est vide. *)
THEOREM SansPas ==
  ASSUME NEW VARIABLE last, x \in Nat, last \in Nat, Low(last)!Clear
  PROVE  Pret(x = 0)!Next
BY DEF Low!Clear, Pret!Next, Pret!Prepare, Pret!Show, Pret!Clear
=============================================================================
