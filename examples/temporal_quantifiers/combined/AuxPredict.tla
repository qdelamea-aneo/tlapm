------------------------------ MODULE AuxPredict ------------------------------
(* One prediction p for the next step that changes v and satisfies C(v, v').   *)
(* This is the statement of the former rule EEProphecy; it is the instance of  *)
(* AuxProphecy for a set D with one element.                                   *)
EXTENDS Integers, TLAPS
CONSTANTS Pi, C(_, _), P(_, _, _)

Possible(v)   == Pi # {} /\ [][C(v, v') => \E i \in Pi : P(i, v, v')]_v
Predict(v, p) == /\ p \in Pi
                 /\ [][/\ v' # v
                       /\ IF C(v, v') THEN P(p, v, v') /\ p' \in Pi
                                      ELSE p' = p]_<<p, v>>

Arr == INSTANCE AuxProphecy WITH D <- {0}, Pi <- Pi,
                                 C <- LAMBDA d, u, w : C(u, w),
                                 P <- LAMBDA d, i, u, w : P(i, u, w)

LEMMA PredictionOf ==
  ASSUME NEW VARIABLE v PROVE Possible(v) => \EE p : Predict(v, p)
<1>1. Arr!Possible(v) => \EE a : Arr!Array(v, a)  BY Arr!ProphecyArray, AAElim
<1>2. Possible(v) => Arr!Possible(v)
  <2>1. [C(v, v') => \E i \in Pi : P(i, v, v')]_v
          => [\A d \in {0} : C(v, v') => \E i \in Pi : P(i, v, v')]_v  OBVIOUS
  <2>. QED BY <2>1, PTL DEF Possible, Arr!Possible
<1>3. ASSUME NEW VARIABLE a PROVE Arr!Array(v, a) => \EE p : Predict(v, p)
  <2>1. ASSUME NEW VARIABLE p PROVE Arr!Array(v, a) /\ [](p = a[0]) => Predict(v, p)
    <3>1. a \in [{0} -> Pi] /\ p = a[0] => p \in Pi  OBVIOUS
    <3>2. a \in [{0} -> Pi] /\ [Arr!Next(v, a)]_<<a, v>> => (a \in [{0} -> Pi])'
      BY DEF Arr!Next
    <3>3. /\ a \in [{0} -> Pi] /\ p = a[0] /\ (p = a[0])' /\ [Arr!Next(v, a)]_<<a, v>>
          => [/\ v' # v
              /\ IF C(v, v') THEN P(p, v, v') /\ p' \in Pi ELSE p' = p]_<<p, v>>
      BY DEF Arr!Next
    <3>. QED BY <3>1, <3>2, <3>3, PTL DEF Arr!Array, Predict
  <2>. QED BY <2>1, EEIntro
<1>4. (\EE a : Arr!Array(v, a)) => \EE p : Predict(v, p)  BY <1>3, EEElim
<1>. QED BY <1>1, <1>2, <1>4, PTL

THEOREM Prediction == \AA v : Possible(v) => \EE p : Predict(v, p)
BY PredictionOf, AAIntro
================================================================================
