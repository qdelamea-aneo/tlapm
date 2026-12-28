---------------------------- MODULE AnnonceRefine ----------------------------
(* Une seule variable auxiliaire : la prophetie p.                            *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)   == INSTANCE QuizLow
Ann(secret) == INSTANCE QuizAnnonce

P == INSTANCE AuxProphecy WITH
       Values <- Nat \ {0},
       Uses   <- LAMBDA u, w : w # 0,
       Good   <- LAMBDA i, u, w : w = i

secretBar(p) == IF x = 0 THEN p ELSE 0

LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE last PROVE Low(last)!Spec => \EE p : P!Prophecy(x, p)
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)  BY P!ProphecyExists, AAElim
<1>2. P!PossibleInit  BY DEF P!PossibleInit
<1>3. [Low(last)!Next]_<<x, last>> => [P!PossibleNext(x)]_x
  BY DEF Low!Next, Low!Show, Low!Clear, P!PossibleNext
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE p
  PROVE  Low(last)!Spec /\ P!Prophecy(x, p) => Ann(secretBar(p))!Spec
<1>. DEFINE Inv  == x \in Nat /\ last \in Nat /\ p \in Nat \ {0}
            Step == [Low(last)!Next]_<<x, last>> /\ [P!ProphecyNext(x, p)]_<<p, x>>
<1>. USE DEF Low!Next, Low!Show, Low!Clear, P!ProphecyNext
<1>1. Low(last)!Init /\ P!ProphecyInit(p) => Inv /\ Ann(secretBar(p))!Init
  BY DEF Low!Init, Ann!Init, P!ProphecyInit, secretBar
<1>2. Inv /\ Step => Inv'  OBVIOUS
<1>3. Inv /\ Step => [Ann(secretBar(p))!Next]_<<x, secretBar(p)>>
  BY DEF Ann!Next, Ann!Show, Ann!Clear, secretBar
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Ann!Spec, P!Prophecy

THEOREM Implements == (\EE last : Low(last)!Spec) => \EE secret : Ann(secret)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE secret : Ann(secret)!Spec
  BY EEElim
<1>2. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(x, p)
               PROVE  \EE secret : Ann(secret)!Spec
  BY <1>2, EEElim
<1>4. Ann(secretBar(p))!Spec  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
==============================================================================
