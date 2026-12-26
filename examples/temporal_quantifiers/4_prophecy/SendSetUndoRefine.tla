--------------------------- MODULE SendSetUndoRefine -------------------------
(* Section 4.3 of "Auxiliary Variables in TLA+": a specification that can   *)
(* undo the choice of a value implements the one that cannot, y hidden:     *)
(*      (\EE y : SU(y)!SpecU)  <=>  (\EE y : SS(y)!Spec)                    *)
(* The proof needs one prediction ("send" or "undo") for EVERY element of   *)
(* y; each is consumed at a different step.                                 *)
EXTENDS TLAPS
CONSTANT Data
VARIABLE x
SU(y) == INSTANCE SendSetUndo        \* the specification with Undo
SS(y) == INSTANCE SendSet            \* the specification without Undo

Pi == {"send", "undo"}
(* The step removes d from u; it is an Undo step iff x does not change.     *)
P == INSTANCE AuxProphecyArray WITH
       Index  <- Data,
       Values <- Pi,
       Uses   <- LAMBDA d, a, b : d \in a[2] /\ d \notin b[2],
       Good   <- LAMBDA d, i, a, b : i = IF b[1] = a[1] THEN "undo" ELSE "send"

Uses(u, d) == d \in u /\ d \notin u'
Right(i)   == i = IF x' = x THEN "undo" ELSE "send"

LEMMA Predictions == ASSUME NEW VARIABLE u PROVE \EE p : P!Prophecy(<<x, u>>, p)
<1>1. P!PossibleInit  BY DEF P!PossibleInit, Pi
<1>2. [P!PossibleNext(<<x, u>>)]_<<x, u>>  BY DEF P!PossibleNext, Pi
<1>3. P!Possible(<<x, u>>) => \EE p : P!Prophecy(<<x, u>>, p)
  BY P!ProphecyExists, AAElim
<1> QED BY <1>1, <1>2, <1>3, PTL DEF P!Possible

(* What a step says about the predictions, without tuples.                  *)
Step(u, p) ==
  /\ <<x, u>>' # <<x, u>>
  /\ p' \in [Data -> Pi]
  /\ \A d \in Data : IF Uses(u, d) THEN Right(p[d]) ELSE p'[d] = p[d]

LEMMA StepOf ==
  ASSUME NEW VARIABLE u, NEW VARIABLE p
  PROVE  [P!ProphecyNext(<<x, u>>, p)]_<<p, <<x, u>>>> => [Step(u, p)]_<<p, <<x, u>>>>
BY DEF P!ProphecyNext, Step, Uses, Right
-----------------------------------------------------------------------------
(* The refinement mapping of the paper. *)
ybar(u, p) == {d \in u : p[d] = "send"}

LEMMA Refinement ==
  ASSUME NEW VARIABLE u, NEW VARIABLE p, NEW VARIABLE w
  PROVE  SU(u)!SpecU /\ P!Prophecy(<<x, u>>, p) /\ [](w = ybar(u, p)) => SS(w)!Spec
<1> DEFINE T == u \subseteq Data /\ p \in [Data -> Pi]
<1>0. SU(u)!NonData = SS(w)!NonData /\ SS(w)!NonData \notin Data
  BY NoSetContainsEverything DEF SU!NonData, SS!NonData
<1>1. SU(u)!Init /\ w = ybar(u, p) => SS(w)!Init
  BY <1>0 DEF SU!Init, SS!Init, ybar
<1>2. SU(u)!Init /\ p \in [Data -> Pi] => T  BY DEF SU!Init
<1>3. T /\ [SU(u)!NextU]_<<x, u>> /\ [Step(u, p)]_<<p, <<x, u>>>> => T'
  BY DEF SU!NextU, SU!Next, SU!Choose, SU!Send, SU!Rcv, SU!Undo, Step
<1>4. /\ T /\ T' /\ w = ybar(u, p) /\ (w = ybar(u, p))'
      /\ [SU(u)!NextU]_<<x, u>> /\ [Step(u, p)]_<<p, <<x, u>>>>
      => [SS(w)!Next]_<<x, w>>
  <2>1. SUFFICES ASSUME T, T', w = ybar(u, p), (w = ybar(u, p))',
                        SU(u)!NextU, Step(u, p)
                 PROVE  [SS(w)!Next]_<<x, w>>
    BY DEF ybar, Step
  <2>2. CASE SU(u)!Choose
    <3>1. PICK d \in Data \ u : u' = u \cup {d}  BY <2>2 DEF SU!Choose
    <3>2. p' = p  BY <2>1, <3>1 DEF Step, Uses
    <3>3. w' = IF p[d] = "send" THEN w \cup {d} ELSE w
      BY <2>1, <3>1, <3>2 DEF ybar
    <3>4. d \notin w /\ x' = x  BY <2>1, <2>2, <3>1 DEF ybar, SU!Choose
    <3> QED BY <3>1, <3>3, <3>4 DEF SS!Next, SS!Choose
  <2>3. CASE SU(u)!Send
    <3>1. x' \in u /\ u' = u \ {x'} /\ x = SS(w)!NonData /\ x' # x
      BY <2>1, <2>3, <1>0 DEF SU!Send
    <3>2. p[x'] = "send"  BY <2>1, <3>1 DEF Step, Uses, Right
    <3>3. \A d \in Data \ {x'} : p'[d] = p[d]
      BY <2>1, <3>1 DEF Step, Uses
    <3>4. x' \in w /\ w' = w \ {x'}  BY <2>1, <3>1, <3>2, <3>3 DEF ybar
    <3> QED BY <3>1, <3>4 DEF SS!Next, SS!Send
  <2>4. CASE SU(u)!Rcv
    <3>1. p' = p  BY <2>1, <2>4 DEF Step, Uses, SU!Rcv
    <3>2. w' = w  BY <2>1, <2>4, <3>1 DEF ybar, SU!Rcv
    <3> QED BY <1>0, <2>4, <3>2 DEF SU!Rcv, SS!Next, SS!Rcv
  <2>5. ASSUME NEW S \in (SUBSET u) \ {{}}, SU(u)!Undo(S)
        PROVE  [SS(w)!Next]_<<x, w>>
    <3>1. x' = x /\ u' = u \ S  BY <2>5 DEF SU!Undo
    <3>2. \A d \in S : p[d] = "undo"
      BY <2>1, <3>1 DEF Step, Uses, Right
    <3>3. \A d \in u \ S : p'[d] = p[d]  BY <2>1, <3>1 DEF Step, Uses
    <3>4. w' = w  BY <2>1, <3>1, <3>2, <3>3 DEF ybar
    <3> QED BY <3>1, <3>4
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF SU!NextU, SU!Next
<1> HIDE DEF T
<1>5. P!Prophecy(<<x, u>>, p) => p \in [Data -> Pi]
  BY PTL DEF P!Prophecy, P!ProphecyInit
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, StepOf, PTL
        DEF P!Prophecy, SU!SpecU, SU!vars, SS!Spec, SS!vars

LEMMA RefineUnderPredictions ==
  ASSUME NEW VARIABLE u
  PROVE  (\EE q : P!Prophecy(<<x, u>>, q)) /\ SU(u)!SpecU => \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE p
      PROVE  P!Prophecy(<<x, u>>, p) /\ SU(u)!SpecU => \EE y : SS(y)!Spec
  <2>1. ASSUME NEW VARIABLE w
        PROVE  P!Prophecy(<<x, u>>, p) /\ SU(u)!SpecU /\ [](w = ybar(u, p))
                 => SS(w)!Spec
    BY Refinement, PTL
  <2> QED BY <2>1, EEIntro
<1> QED BY <1>1, EEElim

THEOREM UndoImplements == (\EE y : SU(y)!SpecU) => \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE u PROVE SU(u)!SpecU => \EE y : SS(y)!Spec
  BY Predictions, RefineUnderPredictions, PTL
<1> QED BY <1>1, EEElim

THEOREM Converse == (\EE y : SS(y)!Spec) => \EE y : SU(y)!SpecU
<1>1. ASSUME NEW VARIABLE u PROVE SS(u)!Spec => \EE y : SU(y)!SpecU
  <2>0. SU(u)!NonData = SS(u)!NonData  BY DEF SU!NonData, SS!NonData
  <2>1. SS(u)!Init => SU(u)!Init  BY <2>0 DEF SU!Init, SS!Init
  <2>2. [SS(u)!Next]_<<x, u>> => [SU(u)!NextU]_<<x, u>>
    BY <2>0 DEF SU!NextU, SU!Next, SU!Choose, SU!Send, SU!Rcv,
                SS!Next, SS!Choose, SS!Send, SS!Rcv
  <2>3. SUFFICES ASSUME SS(u)!Spec PROVE \EE y : SU(y)!SpecU  OBVIOUS
  <2>4. SU(u)!SpecU
    BY <2>1, <2>2, <2>3, PTL DEF SU!SpecU, SU!vars, SS!Spec, SS!vars
  <2> QED BY <2>4, EEIntro
<1> QED BY <1>1, EEElim

THEOREM UndoEquivalence == (\EE y : SU(y)!SpecU) <=> \EE y : SS(y)!Spec
BY UndoImplements, Converse, PTL
=============================================================================
