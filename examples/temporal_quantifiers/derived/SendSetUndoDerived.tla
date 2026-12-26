------------------------- MODULE SendSetUndoDerived -------------------------
(* The theorem of SendSetUndoEE for an ARBITRARY set Data, with the theorem *)
(* ProphecyArray of the library.                                            *)
EXTENDS SendSetUndoEE

Ar == INSTANCE AuxProphecy WITH
        D <- Data, Pi <- Pi,
        C <- LAMBDA d, a, b : d \in a[2] /\ d \notin b[2],
        P <- LAMBDA d, i, a, b : i = IF b[1] = a[1] THEN "undo" ELSE "send"

THEOREM Predictions == ASSUME NEW VARIABLE u PROVE \EE q : Arr(u, Data, q)
<1>1. \EE v : [](v = <<x, u>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x, u>>) => [](v = <<x, u>>)  OBVIOUS
  <2> QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x, u>>) => \EE q : Arr(u, Data, q)
  <2>1. Ar!Possible(v)
    <3>1. /\ Pi # {}
          /\ \A d \in Data : d \in v[2] /\ d \notin v'[2]
               => \E i \in Pi : i = IF v'[1] = v[1] THEN "undo" ELSE "send"
      BY DEF Pi
    <3> QED BY <3>1, PTL DEF Ar!Possible
  <2>2. Ar!Possible(v) => \EE p : Ar!Array(v, p)  BY Ar!ProphecyArray, AAElim
  <2>3. ASSUME NEW VARIABLE p
        PROVE  Ar!Array(v, p) => ([](v = <<x, u>>) => \EE q : Arr(u, Data, q))
    <3>1. v = <<x, u>> /\ (v = <<x, u>>)' /\ [Ar!Next(v, p)]_<<p, v>>
            => [Step(u, Data, p)]_<<p, <<x, u>>>>
      BY DEF Ar!Next, Step, Uses, Right
    <3>2. Ar!Array(v, p) /\ [](v = <<x, u>>) => Arr(u, Data, p)
      BY <3>1, PTL DEF Ar!Array, Arr
    <3> QED BY <3>2, EEIntro
  <2>4. (\EE p : Ar!Array(v, p)) => ([](v = <<x, u>>) => \EE q : Arr(u, Data, q))
    BY <2>3, EEElim
  <2> QED BY <2>1, <2>2, <2>4, PTL
<1> QED BY <1>1, <1>2, EEElim

THEOREM UndoEquivalence == (\EE y : SU(y)!SpecU) <=> \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE u PROVE SU(u)!SpecU => \EE y : SS(y)!Spec
  BY Predictions, RefineUnderPredictions, PTL
<1>2. (\EE y : SU(y)!SpecU) => \EE y : SS(y)!Spec  BY <1>1, EEElim
<1> QED BY <1>2, Converse, PTL
=============================================================================
