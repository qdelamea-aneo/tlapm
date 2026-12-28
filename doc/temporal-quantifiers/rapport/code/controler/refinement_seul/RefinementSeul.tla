---------------------------- MODULE RefinementSeul ----------------------------
(* Le lemme Refinement de QuizRefine, sans \EE ni regle ajoutee.  Les trois modules   *)
(* Aux* de ce dossier ne gardent que les definitions de ceux de la bibliotheque.      *)
(* On le donne a l'amont : voir RefinementSeul.amont.*.log.                           *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)           == INSTANCE QuizLow
High(shown, secret) == INSTANCE QuizHigh

(* u and w are the values of x before and after a step *)
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w # 0 THEN h \cup {w} ELSE h
P == INSTANCE AuxProphecy WITH
       Values <- Nat \ {0},
       Uses   <- LAMBDA u, w : w # 0,                 \* a number is shown
       Good   <- LAMBDA i, u, w : w = i               \* and it is i
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 1,
       Count     <- LAMBDA u, w : IF w = 0 THEN 1 ELSE 0

secretBar(p, s) == IF x = 0 /\ s = 0 THEN p ELSE 0
--------------------------------------------------------------------------------
(* With them, the refinement is an ordinary one: an invariant, and one step    *)
LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE p, NEW VARIABLE s
  PROVE  /\ Low(last)!Spec /\ H!History(x, h) /\ P!Prophecy(x, p) /\ S!After(x, s)
         => High(h, secretBar(p, s))!Spec
<1>. DEFINE Inv == /\ x \in Nat /\ last \in Nat /\ s \in {0, 1} /\ (x # 0 => s = 0)
                   /\ p \in Nat \ {0}
                   /\ h \subseteq Nat /\ \A i \in h : i =< last
            Step == /\ [Low(last)!Next]_<<x, last>>
                    /\ [H!HistoryNext(x, h)]_<<h, x>>
                    /\ [P!ProphecyNext(x, p)]_<<p, x>>
                    /\ [S!AfterNext(x, s)]_<<s, x>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, H!HistoryNext, P!ProphecyNext, S!AfterNext
<1>1. /\ Low(last)!Init /\ H!HistoryInit(x, h) /\ P!ProphecyInit(p) /\ S!AfterInit(x, s)
      => Inv /\ High(h, secretBar(p, s))!Init
  BY DEF Low!Init, High!Init, H!HistoryInit, P!ProphecyInit, S!AfterInit, secretBar
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [High(h, secretBar(p, s))!Next]_<<x, h, secretBar(p, s)>>
  BY DEF High!Next, High!Choose, High!Show, High!Clear, secretBar
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL
         DEF Low!Spec, High!Spec, H!History, P!Prophecy, S!After
--------------------------------------------------------------------------------
================================================================================
