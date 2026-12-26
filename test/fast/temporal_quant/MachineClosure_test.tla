--------------------------- MODULE MachineClosure_test ---------------------------
(* Machine closure of (x=0 /\ [][x'=x+1]_x, WF_x(x'=x+1)): the full theorem,
   with every quantifier step. *)
EXTENDS Naturals, TLAPS
VARIABLE x

S(z) == z = 0 /\ [][z' = z+1]_z
L(z) == WF_z(z' = z+1)

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
C == INSTANCE AuxClock
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : u[1],
       Update <- LAMBDA u, w, h : IF w[2] THEN w[1] ELSE h+1
v(b,t)   == <<x, b, t>>
Rec(b,t,h) == H!History(v(b,t), h)
Goal(b)  == \EE y : S(y) /\ L(y) /\ [](b => y = x)

Inv(b,t,h) == /\ b \in BOOLEAN /\ x \in Nat /\ h \in Nat
              /\ b => h = x
NextAll(b,t,h) == /\ [x' = x+1]_x
                  /\ [b = TRUE /\ b' = FALSE]_b
                  /\ [H!HistoryNext(v(b,t), h)]_<<h, v(b,t)>>

LEMMA Core ==
  ASSUME NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE h
  PROVE  S(x) /\ Cut(b) /\ C!Clock(t) /\ Rec(b,t,h) => S(h) /\ L(h) /\ [](b => h = x)
<1>. USE DEF v, H!HistoryNext
<1>1. x = 0 /\ b = TRUE /\ H!HistoryInit(v(b,t), h) => Inv(b,t,h) /\ h = 0
  BY DEF Inv, H!HistoryInit
<1>2. Inv(b,t,h) => (b => h = x)  BY DEF Inv
<1>3. Inv(b,t,h) /\ NextAll(b,t,h) => Inv(b,t,h)'  BY DEF Inv, NextAll
<1>4. Inv(b,t,h) /\ NextAll(b,t,h) => [h' = h+1]_h  BY DEF Inv, NextAll
<1>5. Inv(b,t,h) /\ b = FALSE /\ NextAll(b,t,h) => (b = FALSE)'  BY DEF Inv, NextAll
<1>6. Inv(b,t,h) /\ NextAll(b,t,h) /\ b = FALSE /\ <<t' = ~t>>_t => <<h' = h+1>>_h
  BY DEF Inv, NextAll
<1>7. S(x) /\ Cut(b) /\ Rec(b,t,h) => [][NextAll(b,t,h)]_<<h, v(b,t)>>
  <2>1. [x' = x+1]_x /\ [b = TRUE /\ b' = FALSE]_b
          /\ [H!HistoryNext(v(b,t), h)]_<<h, v(b,t)>>
           => [NextAll(b,t,h)]_<<h, v(b,t)>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, Rec, H!History
<1>8. [NextAll(b,t,h)]_<<h, v(b,t)>> => NextAll(b,t,h)  BY DEF NextAll
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, PTL DEF S, L, Cut, C!Clock, C!ClockNext, Rec, H!History

THEOREM MachineClosed ==
  S(x) => \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)
<1>1. ASSUME S(x)
      PROVE  \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)
  <2>1. ASSUME NEW VARIABLE b
        PROVE  Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)
    <3>1. ASSUME Cut(b)
          PROVE  \EE y : S(y) /\ L(y) /\ [](b => y = x)
      <4>1. \EE t : C!Clock(t)
        BY C!ClockExists
      <4>2. ASSUME NEW VARIABLE t, C!Clock(t)
            PROVE  \EE y : S(y) /\ L(y) /\ [](b => y = x)
        <5>1. \EE h : Rec(b,t,h)
          BY H!HistoryExists, AAElim DEF Rec
        <5>2. ASSUME NEW VARIABLE h, Rec(b,t,h)
              PROVE  \EE y : S(y) /\ L(y) /\ [](b => y = x)
          <6>1. S(h) /\ L(h) /\ [](b => h = x)
            BY <1>1, <3>1, <4>2, <5>2, Core, PTL
          <6>. QED BY <6>1, EEIntro
        <5>. QED BY <5>1, <5>2, EEElim
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, PTL
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL
=============================================================================
stderr: All [0-9]+ obligations proved
