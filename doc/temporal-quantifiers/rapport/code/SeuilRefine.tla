----------------------------- MODULE SeuilRefine -----------------------------
(* Aucune variable auxiliaire : seuil est une fonction de l'etat, last + 1.   *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)    == INSTANCE QuizLow
Seuil(seuil) == INSTANCE QuizSeuil

LEMMA Refinement ==
  ASSUME NEW VARIABLE last
  PROVE  Low(last)!Spec => Seuil(last + 1)!Spec
<1>. DEFINE Inv == x \in Nat /\ last \in Nat
<1>1. Low(last)!Init => Inv /\ Seuil(last + 1)!Init
  BY DEF Low!Init, Seuil!Init
<1>2. Inv /\ [Low(last)!Next]_<<x, last>> => Inv'
  BY DEF Low!Next, Low!Show, Low!Clear
<1>3. Inv /\ [Low(last)!Next]_<<x, last>> => [Seuil(last + 1)!Next]_<<x, last + 1>>
  BY DEF Low!Next, Low!Show, Low!Clear, Seuil!Next, Seuil!Show, Seuil!Clear
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Seuil!Spec

THEOREM Implements == (\EE last : Low(last)!Spec) => \EE seuil : Seuil(seuil)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE seuil : Seuil(seuil)!Spec
  BY EEElim
<1>2. Seuil(last + 1)!Spec  BY <1>1, Refinement, PTL
<1>. QED BY <1>2, EEIntro
==============================================================================
