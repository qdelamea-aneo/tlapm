------------------------------- MODULE CoinRefine -------------------------------
(* EXAMPLE 2b.  A prophecy variable and a stuttering variable in one proof.    *)
(*                                                                             *)
(*     Low!Spec  <=>  \EE coin : High(coin)!Spec                               *)
(*                                                                             *)
(* An observer cannot tell whether the side is chosen when the coin lands or   *)
(* when it is shown.  The interesting direction is => : between "tossed" and   *)
(* the side, CoinHigh makes one more step, Land, which chooses the side.       *)
(*  1. When Land must happen, CoinLow has not chosen anything, and no history  *)
(*     can help: a PROPHECY variable p predicts the next side shown.           *)
(*  2. CoinLow has no step that could be Land: a STUTTERING variable s inserts *)
(*     one step after every Toss.                                              *)
(* Without s, p is known but Toss would have to be both Toss and Land; without *)
(* p there is a step for Land, but no value (nomap_coin.py, NegCoin.tla).      *)
(*                                                                             *)
(* A stuttering step that comes BEFORE a step and depends on it is already a   *)
(* prediction: see the theorem StutterBefore of the library.                   *)
EXTENDS Integers, TLAPS
CONSTANT Side
ASSUME SideAssump == Side # {} /\ {"ready", "tossed", "none"} \cap Side = {}
VARIABLE x

Low        == INSTANCE CoinLow
High(coin) == INSTANCE CoinHigh

P == INSTANCE AuxPredict WITH
       Pi <- Side,
       C  <- LAMBDA u, w : u = "tossed" /\ w # "tossed",
       P  <- LAMBDA i, u, w : w = i
S == INSTANCE AuxStutter WITH
       K0 <- LAMBDA u : 0,
       K  <- LAMBDA u, w : IF w = "tossed" THEN 1 ELSE 0

coinBar(p, s) == IF x = "tossed" /\ s = 0 THEN p ELSE "none"
--------------------------------------------------------------------------------
LEMMA StutterExists == \EE s : S!After(x, s)
<1>1. /\ 0 \in Nat /\ [][(IF x' = "tossed" THEN 1 ELSE 0) \in Nat]_x
      => \EE s : S!After(x, s)
  BY S!StutterAfter, AAElim
<1>2. 0 \in Nat /\ (IF x' = "tossed" THEN 1 ELSE 0) \in Nat  OBVIOUS
<1>. QED BY <1>1, <1>2, PTL

LEMMA ProphecyExists == Low!Spec => \EE p : P!Predict(x, p)
<1>1. P!Possible(x) => \EE p : P!Predict(x, p)  BY P!Prediction, AAElim
<1>2. [Low!Next]_x => [x = "tossed" /\ x' # "tossed" => \E i \in Side : x' = i]_x
  BY SideAssump DEF Low!Next, Low!Toss, Low!Show, Low!Take
<1>3. Side # {}  BY SideAssump
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible

LEMMA Refinement ==
  ASSUME NEW VARIABLE p, NEW VARIABLE s, NEW VARIABLE c
  PROVE  Low!Spec /\ P!Predict(x, p) /\ S!After(x, s) /\ [](c = coinBar(p, s))
           => High(c)!Spec
<1>. DEFINE Inv == p \in Side /\ s \in {0, 1} /\ (x # "tossed" => s = 0)
            PA  == /\ x' # x
                   /\ IF x = "tossed" /\ x' # "tossed" THEN x' = p /\ p' \in Side
                                                       ELSE p' = p
<1>1. Low!Init /\ p \in Side /\ s = 0 => Inv  BY DEF Low!Init
<1>2. Inv /\ [PA]_<<p, x>> /\ [S!AfterA(x, s)]_<<s, x>> => Inv'
  BY DEF S!AfterA
<1>3. Low!Init /\ s = 0 /\ c = coinBar(p, s) => High(c)!Init
  BY DEF Low!Init, High!Init, coinBar
<1>4. /\ Inv /\ [Low!Next]_x /\ [PA]_<<p, x>> /\ [S!AfterA(x, s)]_<<s, x>>
      /\ c = coinBar(p, s) /\ (c = coinBar(p, s))'
      => [High(c)!Next]_<<x, c>>
  BY SideAssump DEF Low!Next, Low!Toss, Low!Show, Low!Take, S!AfterA, coinBar,
                    High!Next, High!Toss, High!Land, High!Show, High!Take
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL
         DEF Low!Spec, High!Spec, P!Predict, S!After
--------------------------------------------------------------------------------
THEOREM Implements == Low!Spec => \EE coin : High(coin)!Spec
<1>1. SUFFICES ASSUME Low!Spec PROVE \EE coin : High(coin)!Spec  OBVIOUS
<1>2. \EE p : P!Predict(x, p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Predict(x, p) PROVE \EE coin : High(coin)!Spec
  BY <1>2, EEElim
<1>4. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s) PROVE \EE coin : High(coin)!Spec
  BY StutterExists, EEElim
<1>5. ASSUME NEW VARIABLE c PROVE [](c = coinBar(p, s)) => High(c)!Spec
  BY <1>1, <1>3, <1>4, Refinement, PTL
<1>. QED BY <1>5, EEIntro

THEOREM Converse == (\EE coin : High(coin)!Spec) => Low!Spec
<1>1. ASSUME NEW VARIABLE c PROVE High(c)!Spec => Low!Spec
  <2>1. High(c)!Init => Low!Init  BY DEF High!Init, Low!Init
  <2>2. [High(c)!Next]_<<x, c>> => [Low!Next]_x
    BY DEF High!Next, High!Toss, High!Land, High!Show, High!Take,
           Low!Next, Low!Toss, Low!Show, Low!Take
  <2>. QED BY <2>1, <2>2, PTL DEF High!Spec, Low!Spec
<1>. QED BY <1>1, EEElim

THEOREM Equivalence == Low!Spec <=> \EE coin : High(coin)!Spec
BY Implements, Converse, PTL
================================================================================
