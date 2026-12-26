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
(* prediction: see Before in module AuxStuttering.                             *)
EXTENDS Integers, TLAPS
CONSTANT Side
ASSUME SideAssump == Side # {} /\ {"ready", "tossed", "none"} \cap Side = {}
VARIABLE x

Low        == INSTANCE CoinLow
High(coin) == INSTANCE CoinHigh

P == INSTANCE AuxProphecy WITH
       Values <- Side,
       Uses   <- LAMBDA u, w : u = "tossed" /\ w # "tossed",
       Good   <- LAMBDA i, u, w : w = i
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 0,
       Count     <- LAMBDA u, w : IF w = "tossed" THEN 1 ELSE 0

coinBar(p, s) == IF x = "tossed" /\ s = 0 THEN p ELSE "none"
--------------------------------------------------------------------------------
LEMMA StutterExists == \EE s : S!After(x, s)
<1>1. S!Countable(x) => \EE s : S!After(x, s)  BY S!AfterExists, AAElim
<1>2. S!CountableInit(x) /\ S!CountableNext(x)
  BY DEF S!CountableInit, S!CountableNext
<1>. QED BY <1>1, <1>2, PTL DEF S!Countable

LEMMA ProphecyExists == Low!Spec => \EE p : P!Prophecy(x, p)
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)  BY P!ProphecyExists, AAElim
<1>2. [Low!Next]_x => [P!PossibleNext(x)]_x
  BY SideAssump DEF P!PossibleNext, Low!Next, Low!Toss, Low!Show, Low!Take
<1>3. P!PossibleInit  BY SideAssump DEF P!PossibleInit
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible

LEMMA Refinement ==
  ASSUME NEW VARIABLE p, NEW VARIABLE s
  PROVE  Low!Spec /\ P!Prophecy(x, p) /\ S!After(x, s)
           => High(coinBar(p, s))!Spec
<1>. DEFINE Inv == p \in Side /\ s \in {0, 1} /\ (x # "tossed" => s = 0)
<1>1. Low!Init /\ P!ProphecyInit(p) /\ S!AfterInit(x, s) => Inv
  BY DEF Low!Init, P!ProphecyInit, S!AfterInit
<1>2. Inv /\ [P!ProphecyNext(x, p)]_<<p, x>> /\ [S!AfterNext(x, s)]_<<s, x>> => Inv'
  BY DEF P!ProphecyNext, S!AfterNext
<1>3. Low!Init /\ S!AfterInit(x, s) => High(coinBar(p, s))!Init
  BY DEF S!AfterInit, Low!Init, High!Init, coinBar
<1>4. /\ Inv /\ [Low!Next]_x /\ [P!ProphecyNext(x, p)]_<<p, x>> /\ [S!AfterNext(x, s)]_<<s, x>>
      => [High(coinBar(p, s))!Next]_<<x, coinBar(p, s)>>
  BY SideAssump DEF P!ProphecyNext, Low!Next, Low!Toss, Low!Show, Low!Take, S!AfterNext, coinBar,
                    High!Next, High!Toss, High!Land, High!Show, High!Take
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL
         DEF Low!Spec, High!Spec, P!Prophecy, S!After
--------------------------------------------------------------------------------
THEOREM Implements == Low!Spec => \EE coin : High(coin)!Spec
<1>1. SUFFICES ASSUME Low!Spec PROVE \EE coin : High(coin)!Spec  OBVIOUS
<1>2. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(x, p) PROVE \EE coin : High(coin)!Spec
  BY <1>2, EEElim
<1>4. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s) PROVE \EE coin : High(coin)!Spec
  BY StutterExists, EEElim
<1>5. High(coinBar(p, s))!Spec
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
