------------------------------- MODULE NegHour -------------------------------
(* Section 5 of "Auxiliary Variables in TLA+": a 24-hour clock that shows   *)
(* only the hour implements the clock HourMin that shows hour and minute,   *)
(* the minute being hidden.  One step of the first is 60 steps of the       *)
(* second: this needs 59 stuttering steps before every change of h.         *)
(* The stuttering variable is given by theorem Stutter of StutterPace,      *)
(* which uses the rule EEPace once.                                         *)
EXTENDS Integers, TLAPS
VARIABLE h
HM(m) == INSTANCE HourMin
S     == INSTANCE StutterPace WITH x <- h

Init     == h = 0
Next     == h' = (h + 1) % 24
Spec     == Init /\ [][Next]_h
FairSpec == Spec                      \* NO fairness: HidesMinute is FALSE

HMFair(m) == HM(m)!Spec /\ WF_<<h, m>>(HM(m)!Next)

Stut(s)  == S!Stut(59, s)            \* s = 59, 58, ..., 0 between two changes of h
-----------------------------------------------------------------------------
LEMMA StutterExists == \EE s : Stut(s)
<1> DEFINE Has(n) == \EE s : S!Stut(n, s)
<1>1. \A n \in Nat : Has(n)  BY S!Stutter
<1> HIDE DEF Has
<1>2. Has(59)  BY <1>1
<1> QED BY <1>2 DEF Has, Stut

LEMMA Refinement ==
  ASSUME NEW VARIABLE s, NEW VARIABLE w
  PROVE  Spec /\ Stut(s) /\ [](w = 59 - s) => HM(w)!Spec
<1> DEFINE I == s \in 0..59 /\ h \in 0..23
<1>1. Init /\ s = 59 => I  BY DEF Init
<1>2. I /\ [Next]_h /\ [S!Count(59, s)]_<<s, h>> => I'  BY DEF Next, S!Count
<1>3. Init /\ s = 59 /\ w = 59 - s => HM(w)!Init  BY DEF Init, HM!Init
<1>4. /\ I /\ I' /\ w = 59 - s /\ (w = 59 - s)'
      /\ [Next]_h /\ [S!Count(59, s)]_<<s, h>>
      => [HM(w)!Next]_<<h, w>>
  BY DEF Next, S!Count, HM!Next
<1> HIDE DEF I
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, Stut, S!Stut, HM!Spec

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
