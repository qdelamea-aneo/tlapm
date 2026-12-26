------------------------------- MODULE HourDerived -------------------------------
(* Section 5 of "Auxiliary Variables in TLA+": a 24-hour clock that shows   *)
(* only the hour implements the clock HourMin that shows hour and minute,   *)
(* the minute being hidden.  One step of the first is 60 steps of the       *)
(* second: this needs 59 stuttering steps before every change of h.         *)
(* The stuttering variable is given by AuxStutter of the library.           *)
EXTENDS Integers, TLAPS
VARIABLE h
HM(m) == INSTANCE HourMin
S     == INSTANCE AuxStutter WITH K0 <- LAMBDA u : 59, K <- LAMBDA u, w : 59

Init     == h = 0
Next     == h' = (h + 1) % 24
Spec     == Init /\ [][Next]_h
FairSpec == Spec /\ WF_h(Next)

HMFair(m) == HM(m)!Spec /\ WF_<<h, m>>(HM(m)!Next)

Stut(s)  == S!After(h, s)            \* s = 59, 58, ..., 0 between two changes of h
-----------------------------------------------------------------------------
LEMMA StutterExists == \EE s : Stut(s)
<1>1. 59 \in Nat /\ [][59 \in Nat]_h => \EE s : Stut(s)  BY S!StutterAfter, AAElim
<1>2. 59 \in Nat  OBVIOUS
<1> QED BY <1>1, <1>2, PTL

LEMMA Refinement ==
  ASSUME NEW VARIABLE s, NEW VARIABLE w
  PROVE  Spec /\ Stut(s) /\ [](w = 59 - s) => HM(w)!Spec
<1> DEFINE I == s \in 0..59 /\ h \in 0..23
<1>1. Init /\ s = 59 => I  BY DEF Init
<1>2. I /\ [Next]_h /\ [S!AfterA(h, s)]_<<s, h>> => I'  BY DEF Next, S!AfterA
<1>3. Init /\ s = 59 /\ w = 59 - s => HM(w)!Init  BY DEF Init, HM!Init
<1>4. /\ I /\ I' /\ w = 59 - s /\ (w = 59 - s)'
      /\ [Next]_h /\ [S!AfterA(h, s)]_<<s, h>>
      => [HM(w)!Next]_<<h, w>>
  BY DEF Next, S!AfterA, HM!Next
<1> HIDE DEF I
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, Stut, S!After, HM!Spec

LEMMA Fairness ==
  ASSUME NEW VARIABLE w
  PROVE  FairSpec /\ HM(w)!Spec => WF_<<h, w>>(HM(w)!Next)
<1> DEFINE J == h \in 0..23
<1>1. Init => J  BY DEF Init
<1>2. J /\ [Next]_h => J'  BY DEF Next
<1>3. J => ENABLED <<Next>>_h  BY ExpandENABLED DEF Next
<1>4. [HM(w)!Next]_<<h, w>> /\ <<Next>>_h => <<HM(w)!Next>>_<<h, w>>
  OBVIOUS
<1> HIDE DEF J
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF FairSpec, Spec, HM!Spec

THEOREM HidesMinute == FairSpec => \EE m : HMFair(m)
<1>1. ASSUME NEW VARIABLE s PROVE FairSpec /\ Stut(s) => \EE m : HMFair(m)
  <2>1. ASSUME NEW VARIABLE w
        PROVE  FairSpec /\ Stut(s) /\ [](w = 59 - s) => HMFair(w)
    BY Refinement, Fairness, PTL DEF FairSpec, HMFair
  <2> QED BY <2>1, EEIntro
<1> QED BY StutterExists, <1>1, EEElim

THEOREM Converse == (\EE m : HM(m)!Spec) => Spec
<1>1. ASSUME NEW VARIABLE w PROVE HM(w)!Spec => Spec
  <2>1. HM(w)!Init => Init  BY DEF Init, HM!Init
  <2>2. [HM(w)!Next]_<<h, w>> => [Next]_h  BY DEF Next, HM!Next
  <2> QED BY <2>1, <2>2, PTL DEF Spec, HM!Spec
<1> QED BY <1>1, EEElim
=============================================================================
