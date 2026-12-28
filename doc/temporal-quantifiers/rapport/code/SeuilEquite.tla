----------------------------- MODULE SeuilEquite -----------------------------
(* SeuilRefine avec equite.  seuil est alors dans un ENABLED : le temoin est  *)
(* donne par un fait ASSUME NEW VARIABLE w PROVE ... [](w = last + 1) => ...  *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)    == INSTANCE QuizLow
Seuil(seuil) == INSTANCE QuizSeuil

LowFair(last)    == Low(last)!Spec /\ WF_<<x, last>>(Low(last)!Next)
SeuilFair(seuil) == Seuil(seuil)!Spec /\ WF_<<x, seuil>>(Seuil(seuil)!Next)

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE w
  PROVE  LowFair(last) /\ [](w = last + 1) => SeuilFair(w)
<1>. DEFINE Inv == x \in Nat /\ last \in Nat
<1>1. Low(last)!Init /\ w = last + 1 => Inv /\ Seuil(w)!Init
  BY DEF Low!Init, Seuil!Init
<1>2. Inv /\ [Low(last)!Next]_<<x, last>> => Inv'
  BY DEF Low!Next, Low!Show, Low!Clear
<1>3. /\ Inv /\ w = last + 1 /\ (w = last + 1)' /\ [Low(last)!Next]_<<x, last>>
      => [Seuil(w)!Next]_<<x, w>>
  BY DEF Low!Next, Low!Show, Low!Clear, Seuil!Next, Seuil!Show, Seuil!Clear
<1>4. Inv => ENABLED <<Low(last)!Next>>_<<x, last>>
  <2>1. SUFFICES ASSUME Inv
                 PROVE  \E a, b : /\ \/ x = 0 /\ a \in Nat /\ a > last /\ b = a
                                     \/ x # 0 /\ a = 0 /\ b = last
                                  /\ <<a, b>> # <<x, last>>
    BY ExpandENABLED DEF Low!Next, Low!Show, Low!Clear
  <2>2. CASE x = 0
    <3>1. last + 1 \in Nat /\ last + 1 > last /\ last + 1 # 0  BY <2>1
    <3>. QED  BY <2>2, <3>1
  <2>3. CASE x # 0  BY <2>3
  <2>. QED  BY <2>2, <2>3
<1>5. /\ Inv /\ w = last + 1 /\ (w = last + 1)' /\ <<Low(last)!Next>>_<<x, last>>
      => <<Seuil(w)!Next>>_<<x, w>>
  BY DEF Low!Next, Low!Show, Low!Clear, Seuil!Next, Seuil!Show, Seuil!Clear
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL
         DEF LowFair, SeuilFair, Low!Spec, Seuil!Spec

THEOREM Implements == (\EE last : LowFair(last)) => \EE seuil : SeuilFair(seuil)
<1>1. ASSUME NEW VARIABLE last PROVE LowFair(last) => \EE seuil : SeuilFair(seuil)
  <2>1. ASSUME NEW VARIABLE w
        PROVE  LowFair(last) /\ [](w = last + 1) => SeuilFair(w)
    BY Refinement, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, EEElim
==============================================================================
