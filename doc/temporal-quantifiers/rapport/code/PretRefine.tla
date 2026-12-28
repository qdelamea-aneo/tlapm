------------------------------ MODULE PretRefine ------------------------------
(* Une seule variable auxiliaire : le compteur de begaiement s.               *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)  == INSTANCE QuizLow
Pret(pret) == INSTANCE QuizPret

S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 1,
       Count     <- LAMBDA u, w : IF w = 0 THEN 1 ELSE 0

LEMMA StutterExists == \EE s : S!After(x, s)
<1>1. S!Countable(x) => \EE s : S!After(x, s)  BY S!AfterExists, AAElim
<1>2. S!CountableInit(x) /\ S!CountableNext(x)
  BY DEF S!CountableInit, S!CountableNext
<1>. QED BY <1>1, <1>2, PTL DEF S!Countable

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE s
  PROVE  Low(last)!Spec /\ S!After(x, s) => Pret(x = 0 /\ s = 0)!Spec
<1>. DEFINE Inv  == x \in Nat /\ last \in Nat /\ s \in {0, 1} /\ (x # 0 => s = 0)
            Step == [Low(last)!Next]_<<x, last>> /\ [S!AfterNext(x, s)]_<<s, x>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, S!AfterNext
<1>1. Low(last)!Init /\ S!AfterInit(x, s) => Inv /\ Pret(x = 0 /\ s = 0)!Init
  BY DEF Low!Init, Pret!Init, S!AfterInit
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [Pret(x = 0 /\ s = 0)!Next]_<<x, x = 0 /\ s = 0>>
  BY DEF Pret!Next, Pret!Prepare, Pret!Show, Pret!Clear
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Pret!Spec, S!After

THEOREM Implements == (\EE last : Low(last)!Spec) => \EE pret : Pret(pret)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE pret : Pret(pret)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s)
               PROVE  \EE pret : Pret(pret)!Spec
  BY StutterExists, EEElim
<1>3. Pret(x = 0 /\ s = 0)!Spec  BY <1>1, <1>2, Refinement, PTL
<1>. QED BY <1>3, EEIntro
===============================================================================
