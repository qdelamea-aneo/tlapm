----------------------------- MODULE NegMisuse -----------------------------
(* Four common mistakes with auxiliary variables.  An auxiliary variable    *)
(* must exist for EVERY behavior of the visible variables; each theorem     *)
(* below is FALSE because its variable would restrict them.                 *)
(*   EmptySet      a prediction in a set that may be empty.  Counter-model: *)
(*                 S = {}, x constant.                                      *)
(*   TooFewValues  a prediction 0 or 1 of a number that may be 2.           *)
(*   ForcedChange  a clock whose ticks change x.  Counter-model: x constant.*)
(*   VisibleHalf   two variables change together in the implementation and   *)
(*                 one after the other in the specification.  The state in  *)
(*                 between is visible: no stuttering variable can help.     *)
EXTENDS Integers, TLAPS
CONSTANT S
VARIABLES x, y

InS == INSTANCE AuxProphecy WITH Values <- S, Uses <- LAMBDA u, w : TRUE,
                                 Good <- LAMBDA i, u, w : w = i
THEOREM EmptySet == [][\E i \in S : x' = i]_x => \EE p : InS!Prophecy(x, p)
<1>1. InS!Possible(x) => \EE p : InS!Prophecy(x, p)  BY InS!ProphecyExists, AAElim
<1>2. InS!PossibleInit  BY DEF InS!PossibleInit                       (* FAILS *)
<1>3. (\E i \in S : x' = i) => InS!PossibleNext(x)  BY DEF InS!PossibleNext
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF InS!Possible

Bit == INSTANCE AuxProphecy WITH Values <- {0, 1}, Uses <- LAMBDA u, w : TRUE,
                                 Good <- LAMBDA i, u, w : w = i
THEOREM TooFewValues == [][x' \in Nat]_x => \EE p : Bit!Prophecy(x, p)
<1>1. Bit!Possible(x) => \EE p : Bit!Prophecy(x, p)  BY Bit!ProphecyExists, AAElim
<1>2. Bit!PossibleInit  BY DEF Bit!PossibleInit
<1>3. x' \in Nat => Bit!PossibleNext(x)  BY DEF Bit!PossibleNext      (* FAILS *)
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Bit!Possible

C == INSTANCE AuxClock
Forced(t) == C!Clock(t) /\ [][t' # t => x' # x]_t
THEOREM ForcedChange == \EE t : Forced(t)
<1>1. ASSUME NEW VARIABLE t PROVE C!Clock(t) => Forced(t)
  <2>1. [C!ClockNext(t)]_t => [t' # t => x' # x]_t  BY DEF C!ClockNext   (* FAILS *)
  <2>. QED BY <2>1, PTL DEF C!Clock, Forced
<1>2. ASSUME NEW VARIABLE t, C!Clock(t) PROVE \EE u : Forced(u)
  <2>1. Forced(t)  BY <1>1, <1>2, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY C!ClockExists, <1>2, EEElim

Together  == x = 0 /\ y = 0 /\ [][x' = x + 1 /\ y' = y + 1]_<<x, y>>
OneByOne(s) == /\ x = 0 /\ y = 0 /\ s = 0
               /\ [][ \/ s = 0 /\ x' = x + 1 /\ y' = y /\ s' = 1
                      \/ s = 1 /\ x' = x /\ y' = y + 1 /\ s' = 0 ]_<<x, y, s>>
B == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 0, Count <- LAMBDA u, w : 1
THEOREM VisibleHalf == Together => \EE s : OneByOne(s)
<1>1. B!Countable(<<x, y>>) => \EE s : B!After(<<x, y>>, s)  BY B!AfterExists, AAElim
<1>2. B!CountableInit(<<x, y>>) /\ B!CountableNext(<<x, y>>)
  BY DEF B!CountableInit, B!CountableNext
<1>3. ASSUME NEW VARIABLE s PROVE Together /\ B!After(<<x, y>>, s) => OneByOne(s)
  <2>1. /\ [x' = x + 1 /\ y' = y + 1]_<<x, y>>
        /\ [B!AfterNext(<<x, y>>, s)]_<<s, <<x, y>>>>
        => [ \/ s = 0 /\ x' = x + 1 /\ y' = y /\ s' = 1
             \/ s = 1 /\ x' = x /\ y' = y + 1 /\ s' = 0 ]_<<x, y, s>>
    BY DEF B!AfterNext                                                (* FAILS *)
  <2>2. B!AfterInit(<<x, y>>, s) => s = 0  BY DEF B!AfterInit
  <2>. QED BY <2>1, <2>2, PTL DEF Together, OneByOne, B!After
<1>4. ASSUME NEW VARIABLE s, Together, B!After(<<x, y>>, s) PROVE \EE u : OneByOne(u)
  <2>1. OneByOne(s)  BY <1>3, <1>4, PTL
  <2>. QED BY <2>1, EEIntro
<1>5. \EE s : B!After(<<x, y>>, s)  BY <1>1, <1>2, PTL DEF B!Countable
<1>. QED BY <1>5, <1>4, EEElim
=============================================================================
