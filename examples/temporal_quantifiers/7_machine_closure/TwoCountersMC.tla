--------------------------- MODULE TwoCountersMC ---------------------------
(***************************************************************************)
(* Machine closure with TWO fairness conditions on two actions that are    *)
(* always enabled:                                                         *)
(*     S == p = 0 /\ q = 0 /\ [][IncP \/ IncQ]_<<p, q>>                    *)
(*     L == WF_<<p, q>>(IncP) /\ WF_<<p, q>>(IncQ)                         *)
(* After the cut the witness must serve both actions: the clock t is used  *)
(* as a scheduler (IncP at the steps where t is TRUE, IncQ at the others). *)
(***************************************************************************)
EXTENDS Naturals, TLAPS
VARIABLES p, q

Init(m,n) == m = 0 /\ n = 0
IncP(m,n) == m' = m + 1 /\ n' = n
IncQ(m,n) == n' = n + 1 /\ m' = m
Next(m,n) == IncP(m,n) \/ IncQ(m,n)

S(m,n) == Init(m,n) /\ [][Next(m,n)]_<<m,n>>
L(m,n) == WF_<<m,n>>(IncP(m,n)) /\ WF_<<m,n>>(IncQ(m,n))

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(m,n)  == \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                            /\ [](b => y1 = m /\ y2 = n)

C == INSTANCE AuxClock

-----------------------------------------------------------------------------
v(b,t) == <<p, q, b, t>>
H1 == INSTANCE AuxHistory WITH
        Init   <- LAMBDA u : u[1],
        Update <- LAMBDA u, w, h : IF w[3] THEN w[1] ELSE IF u[4] THEN h + 1 ELSE h
H2 == INSTANCE AuxHistory WITH
        Init   <- LAMBDA u : u[2],
        Update <- LAMBDA u, w, h : IF w[3] THEN w[2] ELSE IF u[4] THEN h ELSE h + 1
Rec1(b,t,h1) == H1!History(v(b,t), h1)
Rec2(b,t,h2) == H2!History(v(b,t), h2)

Inv(b,t,h1,h2) == /\ b \in BOOLEAN /\ t \in BOOLEAN
                  /\ h1 \in Nat /\ h2 \in Nat /\ p \in Nat /\ q \in Nat
                  /\ b => h1 = p /\ h2 = q
NextAll(b,t,h1,h2) ==
  /\ [Next(p,q)]_<<p,q>>
  /\ [b = TRUE /\ b' = FALSE]_b
  /\ [C!ClockNext(t)]_t
  /\ [H1!HistoryNext(v(b,t), h1)]_<<h1, v(b,t)>>
  /\ [H2!HistoryNext(v(b,t), h2)]_<<h2, v(b,t)>>

LEMMA Core ==
  ASSUME NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE h1, NEW VARIABLE h2
  PROVE  S(p,q) /\ Cut(b) /\ C!Clock(t) /\ Rec1(b,t,h1) /\ Rec2(b,t,h2)
           => S(h1,h2) /\ L(h1,h2) /\ [](b => h1 = p /\ h2 = q)
<1>. USE DEF v, C!ClockInit, C!ClockNext, H1!HistoryInit, H1!HistoryNext,
              H2!HistoryInit, H2!HistoryNext
<1>1. Init(p,q) /\ b = TRUE /\ C!ClockInit(t)
      /\ H1!HistoryInit(v(b,t), h1) /\ H2!HistoryInit(v(b,t), h2)
        => t = FALSE /\ Inv(b,t,h1,h2) /\ Init(h1,h2)
  BY DEF Inv, Init
<1>2. Inv(b,t,h1,h2) => (b => h1 = p /\ h2 = q)  BY DEF Inv
<1>3. Inv(b,t,h1,h2) /\ NextAll(b,t,h1,h2) => Inv(b,t,h1,h2)'
  BY DEF Inv, NextAll, Next, IncP, IncQ
<1>4. Inv(b,t,h1,h2) /\ NextAll(b,t,h1,h2) => [Next(h1,h2)]_<<h1,h2>>
  BY DEF Inv, NextAll, Next, IncP, IncQ
<1>5. Inv(b,t,h1,h2) /\ b = FALSE /\ NextAll(b,t,h1,h2) => (b = FALSE)'
  BY DEF Inv, NextAll
(* the scheduler: a step of the clock from TRUE is an IncP step of the     *)
(* witness, a step from FALSE is an IncQ step, and the clock alternates    *)
<1>6. Inv(b,t,h1,h2) /\ NextAll(b,t,h1,h2) /\ b = FALSE /\ t = TRUE /\ <<C!ClockNext(t)>>_t
        => <<IncP(h1,h2)>>_<<h1,h2>> /\ (t = FALSE)'
  BY DEF Inv, NextAll, IncP
<1>7. Inv(b,t,h1,h2) /\ NextAll(b,t,h1,h2) /\ b = FALSE /\ t = FALSE /\ <<C!ClockNext(t)>>_t
        => <<IncQ(h1,h2)>>_<<h1,h2>> /\ (t = TRUE)'
  BY DEF Inv, NextAll, IncQ
<1>8. Inv(b,t,h1,h2) /\ NextAll(b,t,h1,h2) /\ ~<<C!ClockNext(t)>>_t
        => ((t = TRUE) <=> (t = TRUE)') /\ ((t = FALSE) <=> (t = FALSE)')
  BY DEF Inv, NextAll
<1>9. Inv(b,t,h1,h2) => t = TRUE \/ t = FALSE  BY DEF Inv
<1>10. S(p,q) /\ Cut(b) /\ C!Clock(t) /\ Rec1(b,t,h1) /\ Rec2(b,t,h2)
        => [][NextAll(b,t,h1,h2)]_<<h1, h2, v(b,t)>>
  <2>1. /\ [Next(p,q)]_<<p,q>>
        /\ [b = TRUE /\ b' = FALSE]_b
        /\ [C!ClockNext(t)]_t
        /\ [H1!HistoryNext(v(b,t), h1)]_<<h1, v(b,t)>>
        /\ [H2!HistoryNext(v(b,t), h2)]_<<h2, v(b,t)>>
        => [NextAll(b,t,h1,h2)]_<<h1, h2, v(b,t)>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, C!Clock, Rec1, H1!History, Rec2, H2!History
<1>11. [NextAll(b,t,h1,h2)]_<<h1, h2, v(b,t)>> => NextAll(b,t,h1,h2)  BY DEF NextAll
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, PTL
     DEF S, L, Cut, C!Clock, Rec1, H1!History, Rec2, H2!History

THEOREM MachineClosed == S(p,q) => CL(p,q)
<1>1. ASSUME S(p,q)
      PROVE  \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                            /\ [](b => y1 = p /\ y2 = q)
  <2>1. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = p /\ y2 = q)
    <3>1. \EE t : C!Clock(t)
      BY C!ClockExists
    <3>2. ASSUME NEW VARIABLE t, C!Clock(t)
          PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = p /\ y2 = q)
      <4>1. \EE h1 : Rec1(b,t,h1)
        BY H1!HistoryExists, AAElim DEF Rec1
      <4>2. ASSUME NEW VARIABLE h1, Rec1(b,t,h1)
            PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = p /\ y2 = q)
        <5>1. \EE h2 : Rec2(b,t,h2)
          BY H2!HistoryExists, AAElim DEF Rec2
        <5>2. ASSUME NEW VARIABLE h2, Rec2(b,t,h2)
              PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                  /\ [](b => y1 = p /\ y2 = q)
          <6>1. S(h1,h2) /\ L(h1,h2) /\ [](b => h1 = p /\ h2 = q)
            BY <1>1, <2>1, <3>2, <4>2, <5>2, Core, PTL
          <6>. QED BY <6>1, EEIntro
        <5>. QED BY <5>1, <5>2, EEElim
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CL
=============================================================================
