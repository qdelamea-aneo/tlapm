------------------------------ MODULE NegHour ------------------------------
(* Negative control for HourRefine: the theorem is FALSE.  Without fairness *)
(* the clock h may stop, but the clock HourMin with fairness never stops.   *)
EXTENDS HourRefine

THEOREM NoFairness == Spec => \EE m : HMFair(m)
<1>1. ASSUME NEW VARIABLE s, NEW VARIABLE w
      PROVE  Spec /\ Stut(s) /\ [](w = 59 - s) => HMFair(w)
  <2>1. h \in 0..23 => ENABLED <<Next>>_h  BY ExpandENABLED DEF Next
  <2>2. [HM(w)!Next]_<<h, w>> /\ <<Next>>_h => <<HM(w)!Next>>_<<h, w>>  OBVIOUS
  <2>3. Init => h \in 0..23  BY DEF Init
  <2>4. h \in 0..23 /\ [Next]_h => (h \in 0..23)'  BY DEF Next
  <2>5. Spec /\ HM(w)!Spec => WF_<<h, w>>(HM(w)!Next)
    BY <2>1, <2>2, <2>3, <2>4, PTL DEF Spec, HM!Spec                  (* FAILS *)
  <2>. QED BY Refinement, <2>5, PTL DEF HMFair
<1>2. ASSUME NEW VARIABLE s PROVE Spec /\ Stut(s) => \EE m : HMFair(m)
  <2>1. ASSUME NEW VARIABLE w
        PROVE  Spec /\ Stut(s) /\ [](w = 59 - s) => HMFair(w)
    BY <1>1, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY StutterExists, <1>2, EEElim
=============================================================================
