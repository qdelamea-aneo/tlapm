--------------------------- MODULE NegUndo ---------------------------
(* Section 4.3 of "Auxiliary Variables in TLA+": a specification that can   *)
(* undo the choice of a value implements the one that cannot, y hidden:     *)
(*      (\EE y : SU(y)!SpecU)  <=>  (\EE y : SS(y)!Spec)                    *)
(* The proof needs one prediction ("send" or "undo") for EVERY element of   *)
(* y; each is consumed at a different step.  The rule EEProphecy makes one  *)
(* prediction; for a finite set Data the array of predictions is built by   *)
(* induction on the number of elements, one use of EEProphecy per element.  *)
EXTENDS Naturals, NaturalsInduction, TLAPS
CONSTANT Data
VARIABLE x
SU(y) == INSTANCE SendSetUndo        \* the specification with Undo
SS(y) == INSTANCE SendSet            \* the specification without Undo

Pi         == {"send", "undo"}
(* The step removes d from u; it is an Undo step iff x does not change.     *)
Uses(u, d) == d \in u /\ d \notin u'
Right(i)   == i = IF x' = x THEN "undo" ELSE "send"

(* one prediction, about the element d *)
One(u, d, q) ==
  /\ q \in Pi
  /\ [][/\ <<x, u>>' # <<x, u>>
        /\ IF Uses(u, d) THEN Right(q) /\ q' = q ELSE q' = q]_<<q, <<x, u>>>>

(* an array of predictions, about the elements of S *)
Step(u, S, p) ==
  /\ <<x, u>>' # <<x, u>>
  /\ p' \in [S -> Pi]
  /\ \A d \in S : /\ Uses(u, d) => Right(p[d])
                  /\ p'[d] = p[d]      \* FALSE: a used prediction is kept
Arr(u, S, p) == p \in [S -> Pi] /\ [][Step(u, S, p)]_<<p, <<x, u>>>>
-----------------------------------------------------------------------------
(* The only action-level work: merging one more prediction in the array.    *)
Merge(S, e, a, b) == [d \in S \cup {e} |-> IF d = e THEN b ELSE a[d]]

LEMMA PredictionStep ==
  ASSUME NEW VARIABLE u
  PROVE  /\ \EE p : Arr(u, {}, p)
         /\ \A S, e : (\EE p : Arr(u, S, p)) => \EE p : Arr(u, S \cup {e}, p)
<1> DEFINE Has(S) == \EE p : Arr(u, S, p)
<1>1. Has({})
  <2>1. ASSUME NEW VARIABLE r
        PROVE  [](r = [d \in {} |-> "send"]) => Arr(u, {}, r)
    <3> DEFINE t == [d \in {} |-> "send"]
    <3>1. r = t => r \in [{} -> Pi]  OBVIOUS
    <3>2. r = t /\ (r = t)' => [Step(u, {}, r)]_<<r, <<x, u>>>>
      BY DEF Step
    <3> QED BY <3>1, <3>2, PTL DEF Arr
  <2> QED BY <2>1, EEIntro
<1>2. ASSUME NEW CONSTANT S, NEW CONSTANT e PROVE Has(S) => Has(S \cup {e})
  <2>1. Uses(u, e) => \E i \in Pi : Right(i)  BY DEF Right, Pi
  <2>2. Pi # {}  BY DEF Pi
  <2>3. (Pi # {}) /\ [][Uses(u, e) => \E i \in Pi : Right(i)]_<<x, u>>
    BY <2>1, <2>2, PTL
  <2>4. \EE q : One(u, e, q)  BY <2>3, EEProphecy
  <2>5. ASSUME NEW VARIABLE a PROVE Arr(u, S, a) => Has(S \cup {e})
    <3>1. ASSUME NEW VARIABLE b
          PROVE  Arr(u, S, a) /\ One(u, e, b) => Has(S \cup {e})
      <4>1. ASSUME NEW VARIABLE r
            PROVE  Arr(u, S, a) /\ One(u, e, b) /\ [](r = Merge(S, e, a, b))
                     => Arr(u, S \cup {e}, r)
        <5>1. a \in [S -> Pi] /\ b \in Pi /\ r = Merge(S, e, a, b)
                => r \in [S \cup {e} -> Pi]
          BY DEF Merge
        <5>2. /\ a \in [S -> Pi] /\ [Step(u, S, a)]_<<a, <<x, u>>>>
              => (a \in [S -> Pi])'
          BY DEF Step
        <5> DEFINE Q == /\ <<x, u>>' # <<x, u>>
                        /\ IF Uses(u, e) THEN Right(b) /\ b' \in Pi ELSE b' = b
        <5>3. b \in Pi /\ [Q]_<<b, <<x, u>>>> => (b \in Pi)'
          OBVIOUS
        <5>4. /\ a \in [S -> Pi] /\ (a \in [S -> Pi])' /\ b \in Pi /\ (b \in Pi)'
              /\ r = Merge(S, e, a, b) /\ (r = Merge(S, e, a, b))'
              /\ [Step(u, S, a)]_<<a, <<x, u>>>> /\ [Q]_<<b, <<x, u>>>>
              => [Step(u, S \cup {e}, r)]_<<r, <<x, u>>>>
          <6>1. SUFFICES ASSUME a \in [S -> Pi], (a \in [S -> Pi])',
                                b \in Pi, (b \in Pi)',
                                r = Merge(S, e, a, b), (r = Merge(S, e, a, b))',
                                [Step(u, S, a)]_<<a, <<x, u>>>>, [Q]_<<b, <<x, u>>>>
                         PROVE  [Step(u, S \cup {e}, r)]_<<r, <<x, u>>>>
            OBVIOUS
          <6>2. CASE <<x, u>>' = <<x, u>>
            <7>1. a' = a /\ b' = b  BY <6>1, <6>2 DEF Step
            <7> QED BY <6>1, <6>2, <7>1 DEF Merge
          <6>3. CASE <<x, u>>' # <<x, u>>
            <7>1. r' \in [S \cup {e} -> Pi]  BY <6>1 DEF Merge
            <7>2. ASSUME NEW d \in S \cup {e}
                  PROVE  IF Uses(u, d) THEN Right(r[d]) ELSE r'[d] = r[d]
              <8>1. CASE d = e  BY <6>1, <6>3, <8>1 DEF Merge
              <8>2. CASE d # e  BY <6>1, <6>3, <8>2 DEF Step, Merge
              <8> QED BY <8>1, <8>2
            <7> QED BY <6>3, <7>1, <7>2 DEF Step
          <6> QED BY <6>2, <6>3
        <5> QED BY <5>1, <5>2, <5>3, <5>4, PTL DEF Arr, One
      <4> QED BY <4>1, EEIntro
    <3> QED BY <2>4, <3>1, EEElim
  <2> QED BY <2>5, EEElim
<1> HIDE DEF Has
<1>3. Has({}) /\ \A S, e : Has(S) => Has(S \cup {e})  BY <1>1, <1>2
<1> QED BY <1>3 DEF Has

THEOREM FinitePredictions ==
  ASSUME NEW VARIABLE u, NEW CONSTANT N \in Nat, NEW CONSTANT enum
  PROVE  \EE p : Arr(u, {enum[i] : i \in 1..N}, p)
<1> DEFINE Has(S) == \EE p : Arr(u, S, p)
           E(n)   == {enum[i] : i \in 1..n}
           HasE(n) == Has(E(n))
<1>1. Has({}) /\ \A S, e : Has(S) => Has(S \cup {e})
  BY PredictionStep, PTL
<1>2. E(0) = {} /\ \A n \in Nat : E(n+1) = E(n) \cup {enum[n+1]}
  OBVIOUS
<1> HIDE DEF Has, E
<1>3. HasE(0)  BY <1>1, <1>2
<1>4. \A n \in Nat : HasE(n) => HasE(n+1)  BY <1>1, <1>2
<1> HIDE DEF HasE
<1>5. \A n \in Nat : HasE(n)  BY <1>3, <1>4, NatInduction, IsaM("blast")
<1>6. HasE(N)  BY <1>5
<1> QED BY <1>6 DEF HasE, Has, E
-----------------------------------------------------------------------------
(* The refinement mapping of the paper. *)
ybar(u, p) == {d \in u : p[d] = "send"}

LEMMA Refinement ==
  ASSUME NEW VARIABLE u, NEW VARIABLE p, NEW VARIABLE w
  PROVE  SU(u)!SpecU /\ Arr(u, Data, p) /\ [](w = ybar(u, p)) => SS(w)!Spec
<1> DEFINE T == u \subseteq Data /\ p \in [Data -> Pi]
<1>0. SU(u)!NonData = SS(w)!NonData /\ SS(w)!NonData \notin Data
  BY NoSetContainsEverything DEF SU!NonData, SS!NonData
<1>1. SU(u)!Init /\ w = ybar(u, p) => SS(w)!Init
  BY <1>0 DEF SU!Init, SS!Init, ybar
<1>2. SU(u)!Init /\ p \in [Data -> Pi] => T  BY DEF SU!Init
<1>3. T /\ [SU(u)!NextU]_<<x, u>> /\ [Step(u, Data, p)]_<<p, <<x, u>>>> => T'
  BY DEF SU!NextU, SU!Next, SU!Choose, SU!Send, SU!Rcv, SU!Undo, Step
<1>4. /\ T /\ T' /\ w = ybar(u, p) /\ (w = ybar(u, p))'
      /\ [SU(u)!NextU]_<<x, u>> /\ [Step(u, Data, p)]_<<p, <<x, u>>>>
      => [SS(w)!Next]_<<x, w>>
  <2>1. SUFFICES ASSUME T, T', w = ybar(u, p), (w = ybar(u, p))',
                        SU(u)!NextU, Step(u, Data, p)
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
<1>5. Arr(u, Data, p) => p \in [Data -> Pi]  BY PTL DEF Arr
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL
        DEF Arr, SU!SpecU, SU!vars, SS!Spec, SS!vars

LEMMA RefineUnderPredictions ==
  ASSUME NEW VARIABLE u
  PROVE  (\EE q : Arr(u, Data, q)) /\ SU(u)!SpecU => \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE p
      PROVE  Arr(u, Data, p) /\ SU(u)!SpecU => \EE y : SS(y)!Spec
  <2>1. ASSUME NEW VARIABLE w
        PROVE  Arr(u, Data, p) /\ SU(u)!SpecU /\ [](w = ybar(u, p))
                 => SS(w)!Spec
    BY Refinement, PTL
  <2> QED BY <2>1, EEIntro
<1> QED BY <1>1, EEElim

THEOREM UndoImplements ==
  ASSUME NEW CONSTANT N \in Nat, NEW CONSTANT enum,
         Data = {enum[i] : i \in 1..N}                    \* Data is finite
  PROVE  (\EE y : SU(y)!SpecU) => \EE y : SS(y)!Spec
<1>1. ASSUME NEW VARIABLE u PROVE SU(u)!SpecU => \EE y : SS(y)!Spec
  <2> DEFINE Has(S) == \EE q : Arr(u, S, q)
  <2>1. Has({enum[i] : i \in 1..N})  BY FinitePredictions, PTL
  <2> HIDE DEF Has
  <2>2. Has(Data)  BY <2>1
  <2> USE DEF Has
  <2> QED BY <2>2, RefineUnderPredictions, PTL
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
=============================================================================
