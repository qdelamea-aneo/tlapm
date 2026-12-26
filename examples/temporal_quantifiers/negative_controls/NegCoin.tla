-------------------------------- MODULE NegCoin --------------------------------
(* Negative controls for CoinRefine: every theorem of this module is FALSE.    *)
(*   ProphecyOnly   the coin lands together with Toss.                         *)
(*   StutterOnly    a step for Land exists, but the side is a guess.           *)
(*   WrongStep      the prediction is for the step Toss instead of Show.       *)
(*   OnlyAfterSide  a side is shown only when a side is already shown.         *)
EXTENDS CoinRefine

THEOREM ProphecyOnly ==
  ASSUME NEW VARIABLE p, NEW VARIABLE c, p \in Side, p' = p, Low!Toss,
         c = (IF x = "tossed" THEN p ELSE "none"), (c = (IF x = "tossed" THEN p ELSE "none"))'
  PROVE  High(c)!Next
BY SideAssump DEF Low!Toss, High!Next, High!Toss, High!Land, High!Show, High!Take

THEOREM StutterOnly ==
  ASSUME NEW VARIABLE s, NEW VARIABLE c, s = 0, s' = 0, Low!Show,
         c = coinBar(CHOOSE i \in Side : TRUE, s),
         (c = coinBar(CHOOSE i \in Side : TRUE, s))'
  PROVE  High(c)!Next
BY SideAssump DEF Low!Show, High!Next, High!Toss, High!Land, High!Show, High!Take, coinBar

Q == INSTANCE AuxProphecy WITH
       Values <- Side,
       Uses   <- LAMBDA u, w : u = "ready" /\ w # "ready",
       Good   <- LAMBDA i, u, w : w = i
THEOREM WrongStep == Low!Spec => \EE p : Q!Prophecy(x, p)
<1>1. Q!Possible(x) => \EE p : Q!Prophecy(x, p)  BY Q!ProphecyExists, AAElim
<1>2. [Low!Next]_x => [Q!PossibleNext(x)]_x
  BY SideAssump DEF Q!PossibleNext, Low!Next, Low!Toss, Low!Show, Low!Take
<1>3. Q!PossibleInit  BY SideAssump DEF Q!PossibleInit
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Q!Possible

THEOREM OnlyAfterSide == (\EE coin : High(coin)!Spec) => [][x' \in Side => x \in Side]_x
<1>1. ASSUME NEW VARIABLE c PROVE High(c)!Spec => [][x' \in Side => x \in Side]_x
  <2>1. [High(c)!Next]_<<x, c>> => [x' \in Side => x \in Side]_x
    BY SideAssump DEF High!Next, High!Toss, High!Land, High!Show, High!Take
  <2>. QED BY <2>1, PTL DEF High!Spec
<1>. QED BY <1>1, EEElim
================================================================================
