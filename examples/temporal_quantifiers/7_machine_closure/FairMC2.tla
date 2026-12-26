------------------------------ MODULE FairMC2 ------------------------------
(***************************************************************************)
(* GENERIC machine closure for WEAK fairness of TWO subactions:            *)
(*   (Init /\ [][Next]_z, WF_z(A1) /\ WF_z(A2)) is machine closed if A1    *)
(* and A2 are subactions of Next.  Same conventions as in module FairMC;   *)
(* the clock is used as a scheduler (A1 when t is TRUE, A2 otherwise).     *)
(* For STRONG fairness of several actions this scheduler does not work: an *)
(* action could be enabled infinitely often, but never at its turn.        *)
(***************************************************************************)
EXTENDS TLAPS
CONSTANTS Init(_), Next(_,_), A1(_,_), A2(_,_)

ASSUME SubAction == \A u, w : (A1(u,w) \/ A2(u,w)) => Next(u,w)

Act1(z) == \E w : w = z' /\ A1(z, w)
Act2(z) == \E w : w = z' /\ A2(z, w)
En1(u)  == \E w : A1(u,w) /\ w # u
En2(u)  == \E w : A2(u,w) /\ w # u

S(z)  == Init(z) /\ [][Next(z, z')]_z
(* WF_z(Act1(z)) /\ WF_z(Act2(z)), see theorem Fairness *)
LW(z) == /\ <>[]En1(z) => []<><<Act1(z)>>_z
         /\ <>[]En2(z) => []<><<Act2(z)>>_z

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(x)    == \AA b : Cut(b) => \EE y : S(y) /\ LW(y) /\ [](b => y = x)

C == INSTANCE AuxClock

Nxt(u,t) == IF t THEN IF En1(u) THEN CHOOSE w : A1(u,w) /\ w # u ELSE u
                 ELSE IF En2(u) THEN CHOOSE w : A2(u,w) /\ w # u ELSE u

R == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : u[1],
       Update <- LAMBDA u, w, h : IF w[2] THEN w[1] ELSE Nxt(h, u[3])
Rec(x,b,t,h) == R!History(<<x,b,t>>, h)

InvB(x,b,t,h) == b \in BOOLEAN /\ t \in BOOLEAN /\ (b => h = x)
NextAll(x,b,t,h) ==
  /\ [Next(x, x')]_x
  /\ [b = TRUE /\ b' = FALSE]_b
  /\ [C!ClockNext(t)]_t
  /\ [R!HistoryNext(<<x,b,t>>, h)]_<<h, <<x,b,t>>>>

LEMMA Core ==
  ASSUME NEW VARIABLE x, NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE h
  PROVE  S(x) /\ Cut(b) /\ C!Clock(t) /\ Rec(x,b,t,h)
           => S(h) /\ LW(h) /\ [](b => h = x)
<1>. USE DEF C!ClockInit, C!ClockNext, R!HistoryInit, R!HistoryNext
<1>1. Init(x) /\ b = TRUE /\ C!ClockInit(t) /\ R!HistoryInit(<<x,b,t>>, h)
        => (t = FALSE) /\ Init(h) /\ InvB(x,b,t,h)
  BY DEF InvB
<1>2. InvB(x,b,t,h) => (b => h = x) /\ (t = TRUE \/ t = FALSE)  BY DEF InvB
<1>3. InvB(x,b,t,h) /\ NextAll(x,b,t,h) => InvB(x,b,t,h)'  BY DEF InvB, NextAll
<1>4. InvB(x,b,t,h) /\ NextAll(x,b,t,h) => [Next(h, h')]_h
  BY SubAction DEF InvB, NextAll, Nxt, En1, En2
<1>5. InvB(x,b,t,h) /\ b = FALSE /\ NextAll(x,b,t,h) => (b = FALSE)'
  BY DEF InvB, NextAll
<1>6. InvB(x,b,t,h) /\ NextAll(x,b,t,h) /\ b = FALSE /\ t = TRUE /\ <<C!ClockNext(t)>>_t
        => (En1(h) => <<Act1(h)>>_h) /\ (t = FALSE)'
  BY DEF InvB, NextAll, Nxt, En1, Act1
<1>7. InvB(x,b,t,h) /\ NextAll(x,b,t,h) /\ b = FALSE /\ t = FALSE /\ <<C!ClockNext(t)>>_t
        => (En2(h) => <<Act2(h)>>_h) /\ (t = TRUE)'
  BY DEF InvB, NextAll, Nxt, En2, Act2
<1>8. InvB(x,b,t,h) /\ NextAll(x,b,t,h) /\ ~<<C!ClockNext(t)>>_t
        => ((t = TRUE) <=> (t = TRUE)') /\ ((t = FALSE) <=> (t = FALSE)')
  BY DEF InvB, NextAll
<1>9. S(x) /\ Cut(b) /\ C!Clock(t) /\ Rec(x,b,t,h)
        => [][NextAll(x,b,t,h)]_<<h, <<x,b,t>>>>
  <2>1. /\ [Next(x, x')]_x
        /\ [b = TRUE /\ b' = FALSE]_b
        /\ [C!ClockNext(t)]_t
        /\ [R!HistoryNext(<<x,b,t>>, h)]_<<h, <<x,b,t>>>>
        => [NextAll(x,b,t,h)]_<<h, <<x,b,t>>>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, C!Clock, Rec, R!History
<1>10. [NextAll(x,b,t,h)]_<<h, <<x,b,t>>>> => NextAll(x,b,t,h)  BY DEF NextAll
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, PTL
     DEF S, LW, Cut, C!Clock, Rec, R!History

THEOREM Fairness ==
  ASSUME NEW VARIABLE z
  PROVE  LW(z) <=> WF_z(Act1(z)) /\ WF_z(Act2(z))
<1>1. (ENABLED <<Act1(z)>>_z) <=> En1(z)  BY ExpandENABLED DEF En1, Act1
<1>2. (ENABLED <<Act2(z)>>_z) <=> En2(z)  BY ExpandENABLED DEF En2, Act2
<1>. QED BY <1>1, <1>2, PTL DEF LW

THEOREM MachineClosed ==
  ASSUME NEW VARIABLE x
  PROVE  S(x) => CL(x)
<1>1. ASSUME S(x)
      PROVE  \AA b : Cut(b) => \EE y : S(y) /\ LW(y) /\ [](b => y = x)
  <2>1. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y : S(y) /\ LW(y) /\ [](b => y = x)
    <3>1. \EE t : C!Clock(t)
      BY C!ClockExists
    <3>2. ASSUME NEW VARIABLE t, C!Clock(t)
          PROVE  \EE y : S(y) /\ LW(y) /\ [](b => y = x)
      <4>1. \EE h : Rec(x,b,t,h)
        BY R!HistoryExists, AAElim DEF Rec
      <4>2. ASSUME NEW VARIABLE h, Rec(x,b,t,h)
            PROVE  \EE y : S(y) /\ LW(y) /\ [](b => y = x)
        <5>1. S(h) /\ LW(h) /\ [](b => h = x)
          BY <1>1, <2>1, <3>2, <4>2, Core, PTL
        <5>. QED BY <5>1, EEIntro
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CL

THEOREM MachineClosedAA == \AA x : S(x) => CL(x)
BY MachineClosed, AAIntro
=============================================================================
