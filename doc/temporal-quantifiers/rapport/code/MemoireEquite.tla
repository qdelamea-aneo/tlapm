---------------------------- MODULE MemoireEquite ----------------------------
(* Section 7.5 : avec equite, l'historique h est un temoin accepte tel quel,  *)
(* parce que c'est une variable declaree.                                     *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)  == INSTANCE QuizLow
Mem(shown) == INSTANCE QuizMemoire
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w # 0 THEN h \cup {w} ELSE h

LowFair(last)  == Low(last)!Spec /\ WF_<<x, last>>(Low(last)!Clear)
MemFair(shown) == Mem(shown)!Spec /\ WF_<<x, shown>>(Mem(shown)!Clear)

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

LEMMA FairRefinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h
  PROVE  LowFair(last) /\ H!History(x, h) => MemFair(h)
<1>1. (ENABLED <<Mem(h)!Clear>>_<<x, h>>) => ENABLED <<Low(last)!Clear>>_<<x, last>>
  BY ExpandENABLED DEF Mem!Clear, Low!Clear
<1>2. <<Low(last)!Clear>>_<<x, last>> /\ [H!HistoryNext(x, h)]_<<h, x>> => <<Mem(h)!Clear>>_<<x, h>>
  BY DEF Mem!Clear, Low!Clear, H!HistoryNext
<1>. QED BY <1>1, <1>2, Refinement, PTL DEF LowFair, MemFair, H!History

THEOREM Implements == (\EE last : LowFair(last)) => \EE shown : MemFair(shown)
<1>1. SUFFICES ASSUME NEW VARIABLE last, LowFair(last)
               PROVE  \EE shown : MemFair(shown)
  BY EEElim
<1>2. \EE h : H!History(x, h)  BY H!HistoryExists, AAElim
<1>3. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE shown : MemFair(shown)
  BY <1>2, EEElim
<1>4. MemFair(h)  BY <1>1, <1>3, FairRefinement, PTL
<1>. QED BY <1>4, EEIntro
==============================================================================
