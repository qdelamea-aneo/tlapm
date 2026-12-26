----------------------------- MODULE CounterMC -----------------------------
(***************************************************************************)
(* Machine closure of the pair (S, L) for the counter                      *)
(*     S == x = 0 /\ [][x' = x+1]_x        L == WF_x(x' = x+1)             *)
(* stated with the temporal quantifiers.  The closure of a formula F(x) is *)
(*     CL_F(x) == \AA b : Cut(b) => \EE y : F(y) /\ [](b => y = x)         *)
(* where the "cut variable" b is TRUE on a finite nonempty prefix of the   *)
(* behavior and FALSE afterwards.  We prove S(x) <=> CL_{S /\ L}(x):       *)
(*   MachineClosed   S => C(S /\ L)   the liveness property L adds no      *)
(*                                    safety constraint to S;              *)
(*   ClosureSafe     C(S /\ L) => S   S is a safety property.              *)
(***************************************************************************)
EXTENDS Naturals, TLAPS
VARIABLE x

S(z) == z = 0 /\ [][z' = z+1]_z
L(z) == WF_z(z' = z+1)

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(z)    == \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = z)

C == INSTANCE AuxClock

-----------------------------------------------------------------------------
(* S => C(S /\ L).  The witness h copies x as long as b holds and counts   *)
(* at every later step of the clock t (or of x).                           *)

v(b,t)   == <<x, b, t>>
R == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : u[1],
       Update <- LAMBDA u, w, h : IF w[2] THEN w[1] ELSE h+1
Rec(b,t,h) == R!History(v(b,t), h)

Inv(b,t,h) == /\ b \in BOOLEAN /\ x \in Nat /\ h \in Nat
              /\ b => h = x
NextAll(b,t,h) == /\ [x' = x+1]_x
                  /\ [b = TRUE /\ b' = FALSE]_b
                  /\ [R!HistoryNext(v(b,t), h)]_<<h, v(b,t)>>

LEMMA Core ==
  ASSUME NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE h
  PROVE  S(x) /\ Cut(b) /\ C!Clock(t) /\ Rec(b,t,h) => S(h) /\ L(h) /\ [](b => h = x)
<1>. USE DEF v, C!ClockNext, R!HistoryInit, R!HistoryNext
<1>1. x = 0 /\ b = TRUE /\ R!HistoryInit(v(b,t), h) => Inv(b,t,h) /\ h = 0
  BY DEF Inv
<1>2. Inv(b,t,h) => (b => h = x)  BY DEF Inv
<1>3. Inv(b,t,h) /\ NextAll(b,t,h) => Inv(b,t,h)'  BY DEF Inv, NextAll
<1>4. Inv(b,t,h) /\ NextAll(b,t,h) => [h' = h+1]_h  BY DEF Inv, NextAll
<1>5. Inv(b,t,h) /\ b = FALSE /\ NextAll(b,t,h) => (b = FALSE)'  BY DEF Inv, NextAll
<1>6. Inv(b,t,h) /\ NextAll(b,t,h) /\ b = FALSE /\ <<C!ClockNext(t)>>_t => <<h' = h+1>>_h
  BY DEF Inv, NextAll
<1>7. S(x) /\ Cut(b) /\ Rec(b,t,h) => [][NextAll(b,t,h)]_<<h, v(b,t)>>
  <2>1. [x' = x+1]_x /\ [b = TRUE /\ b' = FALSE]_b
          /\ [R!HistoryNext(v(b,t), h)]_<<h, v(b,t)>>
           => [NextAll(b,t,h)]_<<h, v(b,t)>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, Rec, R!History
<1>8. [NextAll(b,t,h)]_<<h, v(b,t)>> => NextAll(b,t,h)  BY DEF NextAll
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, PTL DEF S, L, Cut, C!Clock, Rec, R!History

THEOREM MachineClosed == S(x) => CL(x)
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
          BY R!HistoryExists, AAElim DEF Rec
        <5>2. ASSUME NEW VARIABLE h, Rec(b,t,h)
              PROVE  \EE y : S(y) /\ L(y) /\ [](b => y = x)
          <6>1. S(h) /\ L(h) /\ [](b => h = x)
            BY <1>1, <3>1, <4>2, <5>2, Core, PTL
          <6>. QED BY <6>1, EEIntro
        <5>. QED BY <5>1, <5>2, EEElim
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, PTL
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CL

-----------------------------------------------------------------------------
(* C(S /\ L) => S.  The cut is chosen by the proof: c records that x has   *)
(* violated S (history variable), and b falls at the first step of the     *)
(* clock after that, so that the offending step lies inside the prefix.    *)

w(t) == <<x, t>>
B == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : u[1] # 0,
       Update <- LAMBDA u, v1, c : c \/ (v1[1] # u[1] /\ v1[1] # u[1]+1)
F == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : TRUE,
       Update <- LAMBDA u, v1, b : b /\ ~u[3]
Bad(t,c)    == B!History(w(t), c)
Fall(t,c,b) == F!History(<<x, t, c>>, b)

Step(t,c,b) == /\ [C!ClockNext(t)]_t
               /\ [B!HistoryNext(w(t), c)]_<<c, w(t)>>
               /\ [F!HistoryNext(<<x, t, c>>, b)]_<<b, <<x, t, c>>>>
Inw(t,c,b)  == c \in BOOLEAN /\ b \in BOOLEAN /\ (~c => b)

LEMMA Aux ==
  ASSUME NEW VARIABLE t, NEW VARIABLE c, NEW VARIABLE b
  PROVE  C!Clock(t) /\ Bad(t,c) /\ Fall(t,c,b)
           => /\ []Inw(t,c,b)
              /\ [][Step(t,c,b)]_<<x, t, c, b>>
              /\ (c = (x # 0))
<1>. USE DEF w, C!ClockNext, B!HistoryInit, B!HistoryNext, F!HistoryInit, F!HistoryNext
<1>1. B!HistoryInit(w(t), c) /\ F!HistoryInit(<<x, t, c>>, b)
        => Inw(t,c,b) /\ c = (x # 0)  BY DEF Inw
<1>2. Inw(t,c,b) /\ [Step(t,c,b)]_<<x, t, c, b>> => Inw(t,c,b)'  BY DEF Inw, Step
<1>3. /\ [C!ClockNext(t)]_t
      /\ [B!HistoryNext(w(t), c)]_<<c, w(t)>>
      /\ [F!HistoryNext(<<x, t, c>>, b)]_<<b, <<x, t, c>>>>
      => [Step(t,c,b)]_<<x, t, c, b>>
  BY DEF Step
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF C!Clock, Bad, Fall, B!History, F!History

(* if x violates S then b is a cut *)
LEMMA CutOrSafe ==
  ASSUME NEW VARIABLE t, NEW VARIABLE c, NEW VARIABLE b
  PROVE  C!Clock(t) /\ Bad(t,c) /\ Fall(t,c,b) => Cut(b) \/ S(x)
<1>. USE DEF w, C!ClockNext, B!HistoryNext, F!HistoryNext
<1>1. Inw(t,c,b) /\ [Step(t,c,b)]_<<x, t, c, b>> => [b = TRUE /\ b' = FALSE]_b
  BY DEF Inw, Step
<1>2. Inw(t,c,b) /\ c /\ [Step(t,c,b)]_<<x, t, c, b>> => c'
  BY DEF Inw, Step
<1>3. Inw(t,c,b) /\ c /\ [Step(t,c,b)]_<<x, t, c, b>> /\ <<C!ClockNext(t)>>_t => (b = FALSE)'
  BY DEF Inw, Step
<1>4. ~c /\ c = (x # 0) => x = 0  OBVIOUS
<1>5. Inw(t,c,b) /\ ~c' /\ [Step(t,c,b)]_<<x, t, c, b>> => [x' = x+1]_x
  BY DEF Inw, Step
<1>6. Fall(t,c,b) => b = TRUE  BY PTL DEF Fall, F!History, F!HistoryInit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, Aux, PTL DEF C!Clock, Cut, S

(* a behavior of S that agrees with x on the prefix shows that x never
   violates S *)
LEMMA SafeCore ==
  ASSUME NEW VARIABLE t, NEW VARIABLE c, NEW VARIABLE b, NEW VARIABLE y
  PROVE  C!Clock(t) /\ Bad(t,c) /\ Fall(t,c,b) /\ S(y) /\ [](b => y = x) => S(x)
<1>. USE DEF w, C!ClockNext, B!HistoryNext, F!HistoryNext
<1>1. b = TRUE /\ y = 0 /\ (b => y = x) /\ c = (x # 0) => ~c /\ x = 0  OBVIOUS
<1>2. Inw(t,c,b) /\ ~c /\ [Step(t,c,b)]_<<x, t, c, b>> /\ [y' = y+1]_y
        /\ (b => y = x) /\ (b => y = x)'
      => ~c' /\ [x' = x+1]_x
  BY DEF Inw, Step
<1>3. Fall(t,c,b) => b = TRUE  BY PTL DEF Fall, F!History, F!HistoryInit
<1>. QED BY <1>1, <1>2, <1>3, Aux, PTL DEF S

THEOREM ClosureSafe == CL(x) => S(x)
<1>1. ASSUME CL(x) PROVE S(x)
  <2>1. \EE t : C!Clock(t)
    BY C!ClockExists
  <2>2. ASSUME NEW VARIABLE t, C!Clock(t) PROVE S(x)
    <3>1. \EE c : Bad(t,c)
      BY B!HistoryExists, AAElim DEF Bad
    <3>2. ASSUME NEW VARIABLE c, Bad(t,c) PROVE S(x)
      <4>1. \EE b : Fall(t,c,b)
        BY F!HistoryExists, AAElim DEF Fall
      <4>2. ASSUME NEW VARIABLE b, Fall(t,c,b) PROVE S(x)
        <5>1. Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)
          BY <1>1, AAElim DEF CL
        <5>2. Cut(b) \/ S(x)
          BY <2>2, <3>2, <4>2, CutOrSafe, PTL
        <5>3. ASSUME NEW VARIABLE y, S(y) /\ L(y) /\ [](b => y = x) PROVE S(x)
          BY <2>2, <3>2, <4>2, <5>3, SafeCore, PTL
        <5>4. (\EE y : S(y) /\ L(y) /\ [](b => y = x)) => S(x)
          BY <5>3, EEElim
        <5>. QED BY <5>1, <5>2, <5>4, PTL
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, PTL

THEOREM MachineClosure == S(x) <=> CL(x)
BY MachineClosed, ClosureSafe, PTL
-----------------------------------------------------------------------------
(* Another liveness property: L2 is the legal form of "[]<>(x' # x)".      *)
(* Since S /\ L => L2, machine closure of (S, L2) follows from that of     *)
(* (S, L): the closure is monotone (AAElim, EEElim, EEIntro, AAIntro).     *)

L2(z)  == []<><<TRUE>>_z
CL2(z) == \AA b : Cut(b) => \EE y : S(y) /\ L2(y) /\ [](b => y = z)

LEMMA Stronger == ASSUME NEW VARIABLE g PROVE S(g) /\ L(g) => L2(g)
<1>1. g = 0 => g \in Nat  OBVIOUS
<1>2. g \in Nat /\ [g' = g+1]_g => (g \in Nat)'  OBVIOUS
<1>3. g \in Nat => ENABLED <<g' = g+1>>_g  BY ExpandENABLED
<1>4. <<g' = g+1>>_g => <<TRUE>>_g  OBVIOUS
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF S, L, L2

THEOREM MachineClosed2 == S(x) => CL2(x)
<1>1. ASSUME S(x)
      PROVE  \AA b : Cut(b) => \EE y : S(y) /\ L2(y) /\ [](b => y = x)
  <2>1. CL(x)
    BY <1>1, MachineClosed, PTL
  <2>2. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y : S(y) /\ L2(y) /\ [](b => y = x)
    <3>1. Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)
      BY <2>1, AAElim DEF CL
    <3>2. ASSUME NEW VARIABLE g, S(g) /\ L(g) /\ [](b => g = x)
          PROVE  \EE y : S(y) /\ L2(y) /\ [](b => y = x)
      <4>1. S(g) /\ L2(g) /\ [](b => g = x)
        BY <3>2, Stronger, PTL
      <4>. QED BY <4>1, EEIntro
    <3>3. (\EE y : S(y) /\ L(y) /\ [](b => y = x))
            => \EE y : S(y) /\ L2(y) /\ [](b => y = x)
      BY <3>2, EEElim
    <3>. QED BY <2>2, <3>1, <3>3, PTL
  <2>. QED BY <2>2, AAIntro
<1>. QED BY <1>1, PTL DEF CL2
=============================================================================
