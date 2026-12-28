------------------------------- MODULE Canevas -------------------------------
(* La forme generale de la section 7.4, remplie avec QuizMemoire.  Update lit *)
(* la variable interne m, donc la variable observee est le couple <<x, m>>.   *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(m)  == INSTANCE QuizLow WITH last <- m
High(y) == INSTANCE QuizMemoire WITH shown <- y

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w[1] # 0 THEN h \cup {w[2]} ELSE h

ybar(m, h) == h

LEMMA Refinement ==
  ASSUME NEW VARIABLE m, NEW VARIABLE h
  PROVE  Low(m)!Spec /\ H!History(<<x, m>>, h) => High(ybar(m, h))!Spec
<1>. DEFINE Inv  == /\ x \in Nat /\ m \in Nat
                    /\ h \subseteq Nat /\ \A i \in h : i =< m
            Step == /\ [Low(m)!Next]_<<x, m>>
                    /\ [H!HistoryNext(<<x, m>>, h)]_<<h, <<x, m>>>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, H!HistoryNext, ybar
<1>1. Low(m)!Init /\ H!HistoryInit(<<x, m>>, h) => Inv /\ High(ybar(m, h))!Init
  BY DEF Low!Init, High!Init, H!HistoryInit
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [High(ybar(m, h))!Next]_<<x, ybar(m, h)>>
  BY DEF High!Next, High!Show, High!Clear
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, High!Spec, H!History

THEOREM Implements == (\EE m : Low(m)!Spec) => \EE y : High(y)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE m, Low(m)!Spec
               PROVE  \EE y : High(y)!Spec
  BY EEElim
<1>2. \EE h : H!History(<<x, m>>, h)
  BY H!HistoryExists, AAElim
<1>3. SUFFICES ASSUME NEW VARIABLE h, H!History(<<x, m>>, h)
               PROVE  \EE y : High(y)!Spec
  BY <1>2, EEElim
<1>4. High(ybar(m, h))!Spec
  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
==============================================================================
