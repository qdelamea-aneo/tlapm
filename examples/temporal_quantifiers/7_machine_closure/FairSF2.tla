------------------------------ MODULE FairSF2 ------------------------------
(***************************************************************************)
(* GENERIC machine closure for STRONG fairness of TWO subactions:          *)
(*   (Init /\ [][Next]_z, SF_z(A1) /\ SF_z(A2)) is machine closed if A1    *)
(* and A2 are subactions of Next.  Same conventions as in module FairMC.   *)
(*                                                                         *)
(* After the cut the witness needs a scheduler with memory: when both      *)
(* actions are enabled it performs the one that was NOT performed last.    *)
(* The history variable hr therefore holds a pair <<state, last>>, and the *)
(* witness for y is the state function hr[1] (EEIntro, second form).       *)
(***************************************************************************)
EXTENDS Naturals, TLAPS
CONSTANTS Init(_), Next(_,_), A1(_,_), A2(_,_)

ASSUME SubAction == \A u, w : (A1(u,w) \/ A2(u,w)) => Next(u,w)

Act1(z) == \E w : w = z' /\ A1(z, w)
Act2(z) == \E w : w = z' /\ A2(z, w)
En1(u)  == \E w : A1(u,w) /\ w # u
En2(u)  == \E w : A2(u,w) /\ w # u

S(z)  == Init(z) /\ [][Next(z, z')]_z
(* SF_z(Act1(z)) /\ SF_z(Act2(z)), see theorem Fairness *)
LS(z) == /\ []<>En1(z) => []<><<Act1(z)>>_z
         /\ []<>En2(z) => []<><<Act2(z)>>_z

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(x)    == \AA b : Cut(b) => \EE y : S(y) /\ LS(y) /\ [](b => y = x)

C == INSTANCE AuxClock

(* the step of the scheduler from the state u when action r was the last *)
Nxt(u,r) == IF En1(u) /\ (~En2(u) \/ r = 2)
              THEN <<CHOOSE w : A1(u,w) /\ w # u, 1>>
              ELSE IF En2(u) THEN <<CHOOSE w : A2(u,w) /\ w # u, 2>>
                             ELSE <<u, r>>

R == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : <<u[1], 1>>,
       Update <- LAMBDA u, w, hr : IF w[2] THEN <<w[1], hr[2]>> ELSE Nxt(hr[1], hr[2])
Rec(x,b,t,hr) == R!History(<<x,b,t>>, hr)

Inv(x,b,hr) == /\ b \in BOOLEAN
               /\ hr = <<hr[1], hr[2]>> /\ hr[2] \in {1, 2}
               /\ b => hr[1] = x
NextAll(x,b,t,hr) ==
  /\ [Next(x, x')]_x
  /\ [b = TRUE /\ b' = FALSE]_b
  /\ [R!HistoryNext(<<x,b,t>>, hr)]_<<hr, <<x,b,t>>>>

(* the facts about one step, with y for hr[1] *)
Hyp(x,b,t,hr,y) == /\ Inv(x,b,hr) /\ NextAll(x,b,t,hr)
                   /\ y = hr[1] /\ (y = hr[1])'

LEMMA Core ==
  ASSUME NEW VARIABLE x, NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE hr,
         NEW VARIABLE y
  PROVE  S(x) /\ Cut(b) /\ C!Clock(t) /\ Rec(x,b,t,hr) /\ [](y = hr[1])
           => S(y) /\ LS(y) /\ [](b => y = x)
<1>. USE DEF C!ClockNext, R!HistoryInit, R!HistoryNext
<1>1. Init(x) /\ b = TRUE /\ R!HistoryInit(<<x,b,t>>, hr) /\ y = hr[1]
        => Init(y) /\ Inv(x,b,hr)
  BY DEF Inv
<1>2. Inv(x,b,hr) /\ y = hr[1] => (b => y = x)  BY DEF Inv
<1>3. Inv(x,b,hr) /\ NextAll(x,b,t,hr) => Inv(x,b,hr)'
  BY DEF Inv, NextAll, Nxt
<1>4. Hyp(x,b,t,hr,y) => [Next(y, y')]_y
  BY SubAction DEF Hyp, Inv, NextAll, Nxt, En1, En2
<1>5. Inv(x,b,hr) /\ b = FALSE /\ NextAll(x,b,t,hr) => (b = FALSE)'
  BY DEF Inv, NextAll
(* action 1: if it is enabled and action 2 was the last, it is performed   *)
(* at the next step of the clock; "2 was the last" is stable; if it is     *)
(* enabled and 1 was the last, then 1 is performed or 2 becomes the last   *)
<1>6. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En1(y) /\ hr[2] = 2
        => (En1(y) /\ hr[2] = 2)' \/ <<Act1(y)>>_y
  BY DEF Hyp, Inv, NextAll, Nxt, En1, Act1
<1>7. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En1(y) /\ hr[2] = 2 /\ <<C!ClockNext(t)>>_t
        => <<Act1(y)>>_y
  BY DEF Hyp, Inv, NextAll, Nxt, En1, Act1
<1>8. Hyp(x,b,t,hr,y) /\ b = FALSE /\ hr[2] = 2
        => (hr[2] = 2)' \/ <<Act1(y)>>_y
  BY DEF Hyp, Inv, NextAll, Nxt, En1, Act1
<1>9. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En1(y)
        => En1(y)' \/ <<Act1(y)>>_y \/ (hr[2] = 2)'
  BY DEF Hyp, Inv, NextAll, Nxt, En1, Act1
<1>10. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En1(y) /\ <<C!ClockNext(t)>>_t
        => <<Act1(y)>>_y \/ (hr[2] = 2)'
  BY DEF Hyp, Inv, NextAll, Nxt, En1, Act1
(* action 2, symmetrically *)
<1>11. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En2(y) /\ hr[2] = 1
        => (En2(y) /\ hr[2] = 1)' \/ <<Act2(y)>>_y
  BY DEF Hyp, Inv, NextAll, Nxt, En2, Act2
<1>12. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En2(y) /\ hr[2] = 1 /\ <<C!ClockNext(t)>>_t
        => <<Act2(y)>>_y
  BY DEF Hyp, Inv, NextAll, Nxt, En2, Act2
<1>13. Hyp(x,b,t,hr,y) /\ b = FALSE /\ hr[2] = 1
        => (hr[2] = 1)' \/ <<Act2(y)>>_y
  BY DEF Hyp, Inv, NextAll, Nxt, En2, Act2
<1>14. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En2(y)
        => En2(y)' \/ <<Act2(y)>>_y \/ (hr[2] = 1)'
  BY DEF Hyp, Inv, NextAll, Nxt, En2, Act2
<1>15. Hyp(x,b,t,hr,y) /\ b = FALSE /\ En2(y) /\ <<C!ClockNext(t)>>_t
        => <<Act2(y)>>_y \/ (hr[2] = 1)'
  BY DEF Hyp, Inv, NextAll, Nxt, En2, Act2
<1>16. S(x) /\ Cut(b) /\ Rec(x,b,t,hr) => [][NextAll(x,b,t,hr)]_<<hr, <<x,b,t>>>>
  <2>1. /\ [Next(x, x')]_x
        /\ [b = TRUE /\ b' = FALSE]_b
        /\ [R!HistoryNext(<<x,b,t>>, hr)]_<<hr, <<x,b,t>>>>
        => [NextAll(x,b,t,hr)]_<<hr, <<x,b,t>>>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, Rec, R!History
<1>17. [NextAll(x,b,t,hr)]_<<hr, <<x,b,t>>>> => NextAll(x,b,t,hr)  BY DEF NextAll
<1>18. Inv(x,b,hr) /\ NextAll(x,b,t,hr) /\ y = hr[1] /\ (y = hr[1])'
         => Hyp(x,b,t,hr,y)
  BY DEF Hyp
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12,
     <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, PTL
     DEF S, LS, Cut, C!Clock, Rec, R!History

THEOREM Fairness ==
  ASSUME NEW VARIABLE z
  PROVE  LS(z) <=> SF_z(Act1(z)) /\ SF_z(Act2(z))
<1>1. (ENABLED <<Act1(z)>>_z) <=> En1(z)  BY ExpandENABLED DEF En1, Act1
<1>2. (ENABLED <<Act2(z)>>_z) <=> En2(z)  BY ExpandENABLED DEF En2, Act2
<1>. QED BY <1>1, <1>2, PTL DEF LS

THEOREM MachineClosed ==
  ASSUME NEW VARIABLE x
  PROVE  S(x) => CL(x)
<1>1. ASSUME S(x)
      PROVE  \AA b : Cut(b) => \EE y : S(y) /\ LS(y) /\ [](b => y = x)
  <2>1. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y : S(y) /\ LS(y) /\ [](b => y = x)
    <3>1. \EE t : C!Clock(t)
      BY C!ClockExists
    <3>2. ASSUME NEW VARIABLE t, C!Clock(t)
          PROVE  \EE y : S(y) /\ LS(y) /\ [](b => y = x)
      <4>1. \EE hr : Rec(x,b,t,hr)
        BY R!HistoryExists, AAElim DEF Rec
      <4>2. ASSUME NEW VARIABLE hr, Rec(x,b,t,hr)
            PROVE  \EE y : S(y) /\ LS(y) /\ [](b => y = x)
        <5>1. ASSUME NEW VARIABLE y, [](y = hr[1])
              PROVE  S(y) /\ LS(y) /\ [](b => y = x)
          BY <1>1, <2>1, <3>2, <4>2, <5>1, Core, PTL
        <5>. QED BY <5>1, EEIntro
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CL

THEOREM MachineClosedAA == \AA x : S(x) => CL(x)
BY MachineClosed, AAIntro
=============================================================================
