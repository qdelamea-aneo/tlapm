------------------------- MODULE AuxProphecy_proofs -------------------------
(* The proof of the theorem of module AuxProphecy: one prediction is an    *)
(* array of predictions whose index set has one element.                   *)
EXTENDS AuxProphecy, Integers, TLAPS

Arr == INSTANCE AuxProphecyArray WITH Index  <- {0},
                                      Values <- Values,
                                      Uses   <- LAMBDA d, u, w : Uses(u, w),
                                      Good   <- LAMBDA d, i, u, w : Good(i, u, w)

LEMMA ProphecyOf ==
  ASSUME NEW VARIABLE v PROVE Possible(v) => \EE p : Prophecy(v, p)
<1>1. Arr!Possible(v) => \EE a : Arr!Prophecy(v, a)  BY Arr!ProphecyExists, AAElim
<1>2. Possible(v) => Arr!Possible(v)
  <2>1. PossibleInit => Arr!PossibleInit  BY DEF PossibleInit, Arr!PossibleInit
  <2>2. [PossibleNext(v)]_v => [Arr!PossibleNext(v)]_v
    BY DEF PossibleNext, Arr!PossibleNext
  <2>. QED BY <2>1, <2>2, PTL DEF Possible, Arr!Possible
<1>3. ASSUME NEW VARIABLE a PROVE Arr!Prophecy(v, a) => \EE p : Prophecy(v, p)
  <2>1. Arr!ProphecyInit(a) => ProphecyInit(a[0])
    BY DEF Arr!ProphecyInit, ProphecyInit
  <2>2. Arr!ProphecyInit(a) /\ [Arr!ProphecyNext(v, a)]_<<a, v>>
          => Arr!ProphecyInit(a)' /\ [ProphecyNext(v, a[0])]_<<a[0], v>>
    BY DEF Arr!ProphecyInit, Arr!ProphecyNext, ProphecyNext
  <2>3. Arr!Prophecy(v, a) => Prophecy(v, a[0])
    BY <2>1, <2>2, PTL DEF Arr!Prophecy, Prophecy
  <2>. QED BY <2>3, EEIntro
<1>4. (\EE a : Arr!Prophecy(v, a)) => \EE p : Prophecy(v, p)  BY <1>3, EEElim
<1>. QED BY <1>1, <1>2, <1>4, PTL

THEOREM ProphecyExists_proved == \AA v : Possible(v) => \EE p : Prophecy(v, p)
BY ProphecyOf, AAIntro
=============================================================================
