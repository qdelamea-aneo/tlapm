------------------------------ MODULE NegArray ------------------------------
(* What the one-prediction rule does NOT give for an array of predictions.  *)
EXTENDS SendSetUndoEE

(* A1 (true): the array, directly by EEProphecy: refused, wrong shape.      *)
THEOREM A1 == ASSUME NEW VARIABLE u PROVE \EE p : Arr(u, Data, p)
<1>1. (Pi # {}) /\ [][\A d \in Data : Uses(u, d) => \E i \in Pi : Right(i)]_<<x, u>>
  <2>1. \A d \in Data : Uses(u, d) => \E i \in Pi : Right(i)
    BY DEF Right, Pi
  <2>2. Pi # {}  BY DEF Pi
  <2> QED BY <2>1, <2>2, PTL
<1> QED BY <1>1, EEProphecy

(* A2: one prediction whose value is a function on Data.  The rule accepts  *)
(* it (<1>1), but ALL predictions are drawn again when one of them is used, *)
(* so the refinement mapping of the paper is wrong (<1>2 is false).         *)
Some(u)     == \E d \in Data : Uses(u, d)
All(u, f)   == \A d \in Data : Uses(u, d) => Right(f[d])
Fun(u, p)   == /\ p \in [Data -> Pi]
               /\ [][/\ <<x, u>>' # <<x, u>>
                     /\ IF Some(u) THEN All(u, p) /\ p' \in [Data -> Pi]
                                   ELSE p' = p]_<<p, <<x, u>>>>
THEOREM A2 == ASSUME NEW VARIABLE u PROVE SU(u)!SpecU => \EE p : Fun(u, p)
<1>1. ([Data -> Pi] # {}) /\ [][Some(u) => \E f \in [Data -> Pi] : All(u, f)]_<<x, u>>
        => \EE p : Fun(u, p)
  BY EEProphecy
<1>2. [Data -> Pi] # {}
  <2>1. [d \in Data |-> "send"] \in [Data -> Pi]  BY DEF Pi
  <2> QED BY <2>1
<1>3. Some(u) => \E f \in [Data -> Pi] : All(u, f)
  <2>1. [d \in Data |-> IF x' = x THEN "undo" ELSE "send"] \in [Data -> Pi]
    BY DEF Pi
  <2>2. All(u, [d \in Data |-> IF x' = x THEN "undo" ELSE "send"])
    BY DEF All, Right
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL

THEOREM A3 == ASSUME NEW VARIABLE u, NEW VARIABLE p, NEW VARIABLE w,
                     w = ybar(u, p), (w = ybar(u, p))',
                     u \subseteq Data, p \in [Data -> Pi], p' \in [Data -> Pi],
                     SU(u)!Send, Some(u), All(u, p)
              PROVE  w' = w \ {x'}                            \* must fail
BY DEF ybar, All, Uses, Right, SU!Send
=============================================================================
