------------------------------ MODULE NegUndo ------------------------------
(* Negative controls for SendSetUndoRefine: every theorem is FALSE.         *)
(*   KeptAfterUse   a prediction that was used is kept.  Counter-model: d   *)
(*                  is chosen and sent, then chosen again and undone.       *)
(*   AllAtOnce      ONE prediction whose value is a function on Data,       *)
(*                  instead of an array of predictions.  The variable       *)
(*                  exists (AllExists is proved), but one use of it redraws *)
(*                  the predictions of all elements, and the mapping of     *)
(*                  SendSetUndoRefine is wrong.                             *)
EXTENDS SendSetUndoRefine

Kept(u, p) == /\ <<x, u>>' # <<x, u>>
              /\ p' \in [Data -> Pi]
              /\ \A d \in Data : (Uses(u, d) => Right(p[d])) /\ p'[d] = p[d]
THEOREM KeptAfterUse ==
  ASSUME NEW VARIABLE u
  PROVE  SU(u)!SpecU => \EE p : p \in [Data -> Pi] /\ [][Kept(u, p)]_<<p, <<x, u>>>>
<1>1. \EE p : P!Prophecy(<<x, u>>, p)  BY Predictions, PTL
<1>2. ASSUME NEW VARIABLE p
      PROVE  SU(u)!SpecU /\ P!Prophecy(<<x, u>>, p)
               => p \in [Data -> Pi] /\ [][Kept(u, p)]_<<p, <<x, u>>>>
  <2>1. [P!ProphecyNext(<<x, u>>, p)]_<<p, <<x, u>>>> => [Kept(u, p)]_<<p, <<x, u>>>>
    BY StepOf DEF Step, Kept, Uses, Right                         (* FAILS *)
  <2>2. P!ProphecyInit(p) => p \in [Data -> Pi]  BY DEF P!ProphecyInit
  <2>. QED BY <2>1, <2>2, PTL DEF P!Prophecy
<1>3. ASSUME SU(u)!SpecU, NEW VARIABLE p, P!Prophecy(<<x, u>>, p)
      PROVE  \EE q : q \in [Data -> Pi] /\ [][Kept(u, q)]_<<q, <<x, u>>>>
  <2>1. p \in [Data -> Pi] /\ [][Kept(u, p)]_<<p, <<x, u>>>>  BY <1>2, <1>3, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, <1>3, EEElim
-----------------------------------------------------------------------------
All == INSTANCE AuxProphecy WITH
         Values <- [Data -> Pi],
         Uses   <- LAMBDA a, b : \E d \in Data : d \in a[2] /\ d \notin b[2],
         Good   <- LAMBDA f, a, b : \A d \in Data : d \in a[2] /\ d \notin b[2]
                       => f[d] = IF b[1] = a[1] THEN "undo" ELSE "send"

LEMMA AllExists == ASSUME NEW VARIABLE u PROVE \EE p : All!Prophecy(<<x, u>>, p)
<1>1. All!PossibleInit
  <2>1. [d \in Data |-> "send"] \in [Data -> Pi]  BY DEF Pi
  <2>. QED BY <2>1 DEF All!PossibleInit
<1>2. All!PossibleNext(<<x, u>>)
  <2>1. [d \in Data |-> IF x' = x THEN "undo" ELSE "send"] \in [Data -> Pi]  BY DEF Pi
  <2>. QED BY <2>1 DEF All!PossibleNext
<1>3. All!Possible(<<x, u>>) => \EE p : All!Prophecy(<<x, u>>, p)
  BY All!ProphecyExists, AAElim
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF All!Possible

THEOREM AllAtOnce ==
  ASSUME NEW VARIABLE u, NEW VARIABLE p, NEW VARIABLE w,
         w = ybar(u, p), (w = ybar(u, p))', u \subseteq Data, p \in [Data -> Pi],
         SU(u)!Send, All!ProphecyNext(<<x, u>>, p)
  PROVE  SS(w)!Send
BY NoSetContainsEverything
   DEF ybar, Pi, All!ProphecyNext, SU!Send, SS!Send, SU!NonData, SS!NonData   (* FAILS *)
=============================================================================
