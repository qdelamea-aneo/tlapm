----------------------------- MODULE QueueProps -----------------------------
(***************************************************************************)
(* Two properties of the visible variables, proved for the specification   *)
(* with the log and transferred to the specification with the queue.       *)
(***************************************************************************)
EXTENDS QueueLog, NaturalsInduction

(* A value that is not sent is not delivered.                              *)
NoInvention == \A d \in Data : [](in # d) => [](out # d)
(* The last value sent is eventually delivered.                            *)
Delivery    == \A d \in Data : (in = d) ~> (out = d)

HInv(log,pos) == /\ log \in Seq(Data) /\ pos \in 0..Len(log)
                 /\ in \in Data => Len(log) > 0 /\ log[Len(log)] = in
                 /\ out = IF pos = 0 THEN none ELSE log[pos]
-----------------------------------------------------------------------------
LEMMA HInvOk == ASSUME NEW VARIABLE log, NEW VARIABLE pos
                PROVE  L(log,pos)!Spec => []HInv(log,pos)
<1>1. L(log,pos)!Init => HInv(log,pos)  BY NoneNotData DEF L!Init, HInv
<1>2. HInv(log,pos) /\ [L(log,pos)!Next]_(L(log,pos)!vars) => HInv(log,pos)'
  BY DEF HInv, L!Next, L!Send, L!Deliver, L!vars
<1>. QED BY <1>1, <1>2, PTL DEF L!Spec

LEMMA HighSafe == ASSUME NEW VARIABLE log, NEW VARIABLE pos
                  PROVE  L(log,pos)!Spec => NoInvention
<1>1. ASSUME NEW d, d \in Data PROVE L(log,pos)!Spec => ([](in # d) => [](out # d))
  <2>. DEFINE NotIn == \A i \in 1..Len(log) : log[i] # d
  <2>1. L(log,pos)!Init => NotIn  BY DEF L!Init
  <2>2. HInv(log,pos) /\ NotIn /\ [L(log,pos)!Next]_(L(log,pos)!vars) /\ (in # d)' => NotIn'
    BY DEF HInv, L!Next, L!Send, L!Deliver, L!vars
  <2>3. HInv(log,pos) /\ NotIn => out # d  BY <1>1, NoneNotData DEF HInv
  <2>. QED BY <2>1, <2>2, <2>3, HInvOk, PTL DEF L!Spec
<1>. QED BY <1>1 DEF NoInvention

(* Induction on the number n of deliveries that are missing.               *)
LEMMA HighLive == ASSUME NEW VARIABLE log, NEW VARIABLE pos
                  PROVE  L(log,pos)!Spec => Delivery
<1>1. ASSUME NEW d, d \in Data PROVE L(log,pos)!Spec => ((in = d) ~> (out = d))
  <2>. DEFINE P(n) == HInv(log,pos) /\ pos + n \in 1..Len(log) /\ log[pos + n] = d
              G    == out = d
              R(n) == L(log,pos)!Spec => [](P(n) => <>G)
  <2>1. \A n \in Nat : R(n)
    <3>1. R(0)
      <4>1. P(0) => G  BY DEF HInv
      <4>. HIDE DEF P, G
      <4>. QED BY <4>1, PTL
    <3>2. ASSUME NEW n, n \in Nat PROVE R(n) => R(n+1)
      <4>. DEFINE Pn == P(n)  Pm == P(n+1)
      <4>1. Pm /\ [L(log,pos)!Next]_(L(log,pos)!vars) => Pm' \/ Pn'
        <5>1. HInv(log,pos) /\ [L(log,pos)!Next]_(L(log,pos)!vars) => HInv(log,pos)'
          BY DEF HInv, L!Next, L!Send, L!Deliver, L!vars
        <5>. QED BY <5>1, <3>2 DEF HInv, L!Next, L!Send, L!Deliver, L!vars
      <4>2. Pm /\ [L(log,pos)!Next]_(L(log,pos)!vars) /\ <<L(log,pos)!Deliver>>_(L(log,pos)!vars) => Pn'
        <5>1. HInv(log,pos) /\ [L(log,pos)!Next]_(L(log,pos)!vars) => HInv(log,pos)'
          BY DEF HInv, L!Next, L!Send, L!Deliver, L!vars
        <5>. QED BY <5>1, <3>2 DEF HInv, L!Deliver
      <4>3. Pm => L(log,pos)!En
        <5>1. Pm => pos \in Nat /\ pos < Len(log)  BY <3>2 DEF HInv
        <5>2. pos \in Nat /\ pos < Len(log) => L(log,pos)!En
          BY ExpandENABLED DEF L!En, L!Deliver, L!vars
        <5>. QED BY <5>1, <5>2
      <4>. HIDE DEF Pn, Pm, G
      <4>4. (L(log,pos)!Spec => [](Pn => <>G)) => (L(log,pos)!Spec => [](Pm => <>G))
        BY <4>1, <4>2, <4>3, PTL DEF L!Spec, L!Fair, L!En
      <4>. QED BY <4>4 DEF Pn, Pm
    <3>. HIDE DEF R
    <3>. QED BY <3>1, <3>2, NatInduction
  <2>2. L(log,pos)!Spec => []((\E n \in Nat : P(n)) => <>G)
    <3>. HIDE DEF P, G
    <3>1. L(log,pos)!Spec => [](\A n \in Nat : P(n) => <>G)  BY <2>1
    <3>2. (\A n \in Nat : P(n) => <>G) <=> ((\E n \in Nat : P(n)) => <>G)  OBVIOUS
    <3>. QED BY <3>1, <3>2, PTL
  <2>3. HInv(log,pos) /\ in = d => \E n \in Nat : P(n)
    <3>1. HInv(log,pos) /\ in = d => P(Len(log) - pos) \/ pos = Len(log)  BY <1>1 DEF HInv
    <3>2. HInv(log,pos) /\ in = d /\ pos = Len(log) => P(0)  BY <1>1 DEF HInv
    <3>3. HInv(log,pos) => Len(log) - pos \in Nat  BY DEF HInv
    <3>. HIDE DEF P
    <3>. QED BY <3>1, <3>2, <3>3
  <2>. HIDE DEF P
  <2>. QED BY <2>2, <2>3, HInvOk, PTL
<1>. QED BY <1>1 DEF Delivery
-----------------------------------------------------------------------------
THEOREM HighProps == (\EE log, pos : L(log,pos)!Spec) => NoInvention /\ Delivery
<1>1. ASSUME NEW VARIABLE log, NEW VARIABLE pos PROVE L(log,pos)!Spec => NoInvention /\ Delivery
  BY HighSafe, HighLive, PTL
<1>. QED BY <1>1, EEElim

THEOREM LowProps == (\EE q : Q(q)!Spec) => NoInvention /\ Delivery
BY Refines, HighProps
=============================================================================
