---------------------------- MODULE MemoireRefine ----------------------------
(* Une seule variable auxiliaire : l'historique h.                            *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)  == INSTANCE QuizLow
Mem(shown) == INSTANCE QuizMemoire

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w # 0 THEN h \cup {w} ELSE h

LEMMA HistoryExists == \EE h : H!History(x, h)
BY H!HistoryExists, AAElim

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h
  PROVE  Low(last)!Spec /\ H!History(x, h) => Mem(h)!Spec
<1>. DEFINE Inv  == /\ x \in Nat /\ last \in Nat
                    /\ h \subseteq Nat /\ \A i \in h : i =< last
            Step == [Low(last)!Next]_<<x, last>> /\ [H!HistoryNext(x, h)]_<<h, x>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, H!HistoryNext
<1>1. Low(last)!Init /\ H!HistoryInit(x, h) => Inv /\ Mem(h)!Init
  BY DEF Low!Init, Mem!Init, H!HistoryInit
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [Mem(h)!Next]_<<x, h>>
  BY DEF Mem!Next, Mem!Show, Mem!Clear
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Mem!Spec, H!History

THEOREM Implements == (\EE last : Low(last)!Spec) => \EE shown : Mem(shown)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE shown : Mem(shown)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE shown : Mem(shown)!Spec
  BY HistoryExists, EEElim
<1>3. Mem(h)!Spec  BY <1>1, <1>2, Refinement, PTL
<1>. QED BY <1>3, EEIntro
==============================================================================
