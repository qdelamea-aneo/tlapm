----------------------------- MODULE ProdConsMC -----------------------------
(***************************************************************************)
(* Machine closure for a specification with two variables, two actions and *)
(* weak fairness on ONE of the actions: the module ProdCons,               *)
(*   Safe == Init /\ [][Put \/ Get]_<<p, q>>     Fair == WF_<<p, q>>(Get)  *)
(* Theorem MachineClosed: Safe => C(Safe /\ Fair), where the closure is    *)
(* written with the cut variable b (see CounterMC).  DIRECT proof: the     *)
(* witness is a pair of history variables driven by a clock.               *)
(*                                                                         *)
(* The closure speaks about the specification "with y1, y2 for p, q".      *)
(* tlapm cannot reason about the fairness formula of a parametrised        *)
(* instance of ProdCons, so the specification is restated here with the    *)
(* variables as parameters (S and L), and lemma Faithful checks that the   *)
(* restatement is the original for the declared variables.                 *)
(***************************************************************************)
EXTENDS ProdCons, TLAPS

SInit(m,n) == m = 0 /\ n = 0
SPut(m,n)  == m = n /\ m' = m + 1 /\ n' = n
SGet(m,n)  == m # n /\ n' = n + 1 /\ m' = m
SNext(m,n) == SPut(m,n) \/ SGet(m,n)

S(m,n) == SInit(m,n) /\ [][SNext(m,n)]_<<m,n>>
L(m,n) == WF_<<m,n>>(SGet(m,n))

LEMMA Faithful == /\ Safe <=> S(p,q)
                  /\ Fair <=> L(p,q)
                  /\ Spec <=> S(p,q) /\ L(p,q)
BY DEF Spec, Safe, Fair, Init, Next, Put, Get, vars, S, L, SInit, SNext, SPut, SGet

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(m,n)  == \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                            /\ [](b => y1 = m /\ y2 = n)

C == INSTANCE AuxClock

-----------------------------------------------------------------------------
(* The witness <<h1, h2>> copies <<p, q>> as long as b holds.  Afterwards, *)
(* at every step of the clock (or of p, q), it performs Get if Get is      *)
(* enabled (h1 # h2), and stutters otherwise.                              *)
v(b,t)     == <<p, q, b, t>>
v2(b,t,h1) == <<p, q, b, t, h1>>
H1 == INSTANCE AuxHistory WITH
        Init   <- LAMBDA u : u[1],
        Update <- LAMBDA u, w, h : IF w[3] THEN w[1] ELSE h
H2 == INSTANCE AuxHistory WITH                     \* u[5] is h1
        Init   <- LAMBDA u : u[2],
        Update <- LAMBDA u, w, h : IF w[3] THEN w[2] ELSE IF u[5] # h THEN h + 1 ELSE h
Rec1(b,t,h1)    == H1!History(v(b,t), h1)
Rec2(b,t,h1,h2) == H2!History(v2(b,t,h1), h2)

Inv(b,h1,h2) == /\ b \in BOOLEAN /\ h1 \in Nat /\ h2 \in Nat
                /\ p \in Nat /\ q \in Nat
                /\ b => h1 = p /\ h2 = q
NextAll(b,t,h1,h2) ==
  /\ [SNext(p,q)]_<<p,q>>
  /\ [b = TRUE /\ b' = FALSE]_b
  /\ [H1!HistoryNext(v(b,t), h1)]_<<h1, v(b,t)>>
  /\ [H2!HistoryNext(v2(b,t,h1), h2)]_<<h2, v2(b,t,h1)>>

LEMMA Core ==
  ASSUME NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE h1, NEW VARIABLE h2
  PROVE  S(p,q) /\ Cut(b) /\ C!Clock(t) /\ Rec1(b,t,h1) /\ Rec2(b,t,h1,h2)
           => S(h1,h2) /\ L(h1,h2) /\ [](b => h1 = p /\ h2 = q)
<1>. USE DEF v, v2, C!ClockNext, H1!HistoryInit, H1!HistoryNext,
              H2!HistoryInit, H2!HistoryNext
<1>1. SInit(p,q) /\ b = TRUE
      /\ H1!HistoryInit(v(b,t), h1) /\ H2!HistoryInit(v2(b,t,h1), h2)
        => Inv(b,h1,h2) /\ SInit(h1,h2)
  BY DEF Inv, SInit
<1>2. Inv(b,h1,h2) => (b => h1 = p /\ h2 = q)  BY DEF Inv
<1>3. Inv(b,h1,h2) /\ NextAll(b,t,h1,h2) => Inv(b,h1,h2)'
  BY DEF Inv, NextAll, SNext, SPut, SGet
<1>4. Inv(b,h1,h2) /\ NextAll(b,t,h1,h2) => [SNext(h1,h2)]_<<h1,h2>>
  BY DEF Inv, NextAll, SNext, SPut, SGet
<1>5. Inv(b,h1,h2) /\ b = FALSE /\ NextAll(b,t,h1,h2) => (b = FALSE)'
  BY DEF Inv, NextAll
<1>6. Inv(b,h1,h2) /\ NextAll(b,t,h1,h2) /\ b = FALSE /\ h1 # h2 /\ <<C!ClockNext(t)>>_t
        => <<SGet(h1,h2)>>_<<h1,h2>>
  BY DEF Inv, NextAll, SGet
<1>7. (ENABLED <<SGet(h1,h2)>>_<<h1,h2>>) => h1 # h2
  BY ExpandENABLED DEF SGet
<1>8. S(p,q) /\ Cut(b) /\ Rec1(b,t,h1) /\ Rec2(b,t,h1,h2)
        => [][NextAll(b,t,h1,h2)]_<<h1, h2, v(b,t)>>
  <2>1. /\ [SNext(p,q)]_<<p,q>>
        /\ [b = TRUE /\ b' = FALSE]_b
        /\ [H1!HistoryNext(v(b,t), h1)]_<<h1, v(b,t)>>
        /\ [H2!HistoryNext(v2(b,t,h1), h2)]_<<h2, v2(b,t,h1)>>
        => [NextAll(b,t,h1,h2)]_<<h1, h2, v(b,t)>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, Rec1, H1!History, Rec2, H2!History
<1>9. [NextAll(b,t,h1,h2)]_<<h1, h2, v(b,t)>> => NextAll(b,t,h1,h2)  BY DEF NextAll
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, PTL
     DEF S, L, Cut, C!Clock, Rec1, H1!History, Rec2, H2!History

THEOREM MachineClosed == Safe => CL(p,q)
<1>0. Safe => S(p,q)
  BY Faithful
<1>1. ASSUME S(p,q)
      PROVE  \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                            /\ [](b => y1 = p /\ y2 = q)
  <2>1. ASSUME NEW VARIABLE b
        PROVE  Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                      /\ [](b => y1 = p /\ y2 = q)
    <3>1. ASSUME Cut(b)
          PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = p /\ y2 = q)
      <4>1. \EE t : C!Clock(t)
        BY C!ClockExists
      <4>2. ASSUME NEW VARIABLE t, C!Clock(t)
            PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = p /\ y2 = q)
        <5>1. \EE h1 : Rec1(b,t,h1)
          BY H1!HistoryExists, AAElim DEF Rec1
        <5>2. ASSUME NEW VARIABLE h1, Rec1(b,t,h1)
              PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = p /\ y2 = q)
          <6>1. \EE h2 : Rec2(b,t,h1,h2)
            BY H2!HistoryExists, AAElim DEF Rec2
          <6>2. ASSUME NEW VARIABLE h2, Rec2(b,t,h1,h2)
                PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                    /\ [](b => y1 = p /\ y2 = q)
            <7>1. S(h1,h2) /\ L(h1,h2) /\ [](b => h1 = p /\ h2 = q)
              BY <1>1, <3>1, <4>2, <5>2, <6>2, Core, PTL
            <7>. QED BY <7>1, EEIntro
          <6>. QED BY <6>1, <6>2, EEElim
        <5>. QED BY <5>1, <5>2, EEElim
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, PTL
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>0, <1>1, PTL DEF CL
=============================================================================
