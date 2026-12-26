------------------------ MODULE SendSetUndoDerivedT -------------------------
(* The theorem of SendSetUndoEE for an ARBITRARY set Data, with the theorem *)
(* ProphecyArray of the library.                                            *)
EXTENDS SendSetUndoEE

Ar == INSTANCE AuxProphecyT WITH
        D <- Data, Pi <- Pi,
        C <- LAMBDA d, a, b : d \in a[2] /\ d \notin b[2],
        P <- LAMBDA d, i, a, b : i = IF b[1] = a[1] THEN "undo" ELSE "send"

THEOREM Predictions == ASSUME NEW VARIABLE u PROVE \EE q : Arr(u, Data, q)
<1>1. Ar!Possible(<<x, u>>) => \EE p : Ar!Array(<<x, u>>, p)  BY Ar!ProphecyArray2, AAElim
<1>2. Ar!Possible(<<x, u>>)
  <2>1. /\ Pi # {}
        /\ \A d \in Data : d \in <<x, u>>[2] /\ d \notin <<x, u>>'[2]
             => \E i \in Pi : i = IF <<x, u>>'[1] = <<x, u>>[1] THEN "undo" ELSE "send"
    BY DEF Pi
  <2> QED BY <2>1, PTL DEF Ar!Possible
<1>3. ASSUME NEW VARIABLE p PROVE Ar!Array(<<x, u>>, p) => \EE q : Arr(u, Data, q)
  <2>1. [Ar!Next(<<x, u>>, p)]_<<p, <<x, u>>>> => [Step(u, Data, p)]_<<p, <<x, u>>>>
    BY DEF Ar!Next, Step, Uses, Right
  <2>2. Ar!Array(<<x, u>>, p) => Arr(u, Data, p)  BY <2>1, PTL DEF Ar!Array, Arr
  <2> QED BY <2>2, EEIntro
<1>4. (\EE p : Ar!Array(<<x, u>>, p)) => \EE q : Arr(u, Data, q)  BY <1>3, EEElim
<1> QED BY <1>1, <1>2, <1>4, PTL

THEOREM UndoEquivalence == (\EE y : SU(y)!SpecU) <=> \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE u PROVE SU(u)!SpecU => \EE y : SS(y)!Spec
  BY Predictions, RefineUnderPredictions, PTL
<1>2. (\EE y : SU(y)!SpecU) => \EE y : SS(y)!Spec  BY <1>1, EEElim
<1> QED BY <1>2, Converse, PTL
=============================================================================
