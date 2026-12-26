------------------------------ MODULE QuizRefine ------------------------------
(* A history, a prophecy and a stuttering variable in one short proof.         *)
(*                                                                             *)
(*   (\EE last : Low(last)!Spec) => \EE shown, secret : High(shown, secret)!Spec *)
(*                                                                             *)
(* Read QuizLow and QuizHigh first.  To prove the implication, we must give    *)
(* the values of shown and secret along every behavior of QuizLow.  No         *)
(* function of the state (x, last) can do it, for three reasons:               *)
(*                                                                             *)
(*  1. The past.  After 1, 5 and after 4, 5, QuizLow is in the same state, but *)
(*     shown is {1, 5} or {4, 5}.  The HISTORY variable h is the set of the    *)
(*     numbers shown.                                                          *)
(*  2. The future.  secret is the number that will be shown next, and QuizLow  *)
(*     has not chosen it yet.  The PROPHECY variable p predicts it: whenever a *)
(*     number is shown, it is the value that p had before.                     *)
(*  3. A missing step.  QuizLow has no step for Choose.  The STUTTERING        *)
(*     variable s inserts one, each time that the board becomes blank: s is 1  *)
(*     when the board becomes blank, a step that changes nothing else sets it  *)
(*     to 0, and only then the next number is shown.                           *)
(*                                                                             *)
(* The library says that each of the three variables exists, for every         *)
(* behavior of x that satisfies the condition of its module:                   *)
(*     AuxHistory      no condition                                            *)
(*     AuxStuttering   the numbers of steps are natural numbers: here they are *)
(*                     0 and 1, for any behavior of x                          *)
(*     AuxProphecy     whenever a number is shown, one of the predictions in   *)
(*                     Values agrees with it: the number is in Nat \ {0}.      *)
(*                     This is not true for any behavior of x, but it is for   *)
(*                     those of QuizLow.                                       *)
(* So the lemma ProphecyExists assumes Low(last)!Spec, and the two others      *)
(* assume nothing.  The three values are then combined in the mapping:         *)
(*     shown = h            secret = p after the inserted step, and before 0   *)
(*                                                                             *)
(* NegQuiz shows how the proof fails without one of them.                      *)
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
(* The three variables exist *)
LEMMA HistoryExists == \EE h : H!History(x, h)
BY H!HistoryExists, AAElim

LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE last PROVE Low(last)!Spec => \EE p : P!Prophecy(x, p)
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)  BY P!ProphecyExists, AAElim
<1>2. P!PossibleInit  BY DEF P!PossibleInit
<1>3. [Low(last)!Next]_<<x, last>> => [P!PossibleNext(x)]_x
  BY DEF Low!Next, Low!Show, Low!Clear, P!PossibleNext
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible

LEMMA StutterExists == \EE s : S!After(x, s)
<1>1. S!Countable(x) => \EE s : S!After(x, s)  BY S!AfterExists, AAElim
<1>2. S!CountableInit(x) /\ S!CountableNext(x)
  BY DEF S!CountableInit, S!CountableNext
<1>. QED BY <1>1, <1>2, PTL DEF S!Countable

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
THEOREM Implements ==
  (\EE last : Low(last)!Spec) => \EE shown, secret : High(shown, secret)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY HistoryExists, EEElim
<1>3. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
<1>4. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(x, p)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY <1>3, EEElim
<1>5. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s)
               PROVE  \EE shown, secret : High(shown, secret)!Spec
  BY StutterExists, EEElim
<1>6. High(h, secretBar(p, s))!Spec  BY <1>1, <1>2, <1>4, <1>5, Refinement, PTL
<1>. QED BY <1>6, EEIntro
================================================================================
