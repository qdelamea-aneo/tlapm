------------------------------- MODULE FairMC -------------------------------
(***************************************************************************)
(* GENERIC machine closure for a fairness condition on a subaction.        *)
(*                                                                         *)
(* A specification with one (possibly tuple-valued) variable z is given by *)
(* constant operators: Init(u) for the initial states, Next(u,w) for the   *)
(* steps from the state u to the state w, and A(u,w) for the fair action.  *)
(* If A is a subaction of Next then                                        *)
(*    (Init /\ [][Next]_z, WF_z(A))  and  (Init /\ [][Next]_z, SF_z(A))    *)
(* are machine closed.  The closure is expressed with the cut variable b:  *)
(*    CL_F(x) == \AA b : Cut(b) => \EE y : F(y) /\ [](b => y = x).         *)
(***************************************************************************)
EXTENDS TLAPS
CONSTANTS Init(_), Next(_,_), A(_,_)

ASSUME SubAction == \A u, w : A(u,w) => Next(u,w)

(* The action "A(z, z')" is written with a bound variable, because the     *)
(* expansion of ENABLED refuses a declared operator with a primed          *)
(* argument.                                                               *)
(* En(z) is ENABLED <<Act(z)>>_z (theorem EnabledAct).  LW(z) and LS(z)    *)
(* are WF_z(Act(z)) and SF_z(Act(z)) (theorem Fairness); they are defined  *)
(* with En because tlapm cannot instantiate a module with a definition     *)
(* whose parameter occurs in the scope of ENABLED.                         *)
Act(z) == \E w : w = z' /\ A(z, w)
En(u)  == \E w : A(u,w) /\ w # u

S(z)  == Init(z) /\ [][Next(z, z')]_z
LW(z) == <>[]En(z) => []<><<Act(z)>>_z
LS(z) == []<>En(z) => []<><<Act(z)>>_z

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
(* closure of S /\ LW /\ LS, and closure of S *)
CL(x)    == \AA b : Cut(b) => \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
CLS(x)   == \AA b : Cut(b) => \EE y : S(y) /\ [](b => y = x)

C == INSTANCE AuxClock

(* the step that the witness takes in the state u *)
Nxt(u) == IF En(u) THEN CHOOSE w : A(u,w) /\ w # u ELSE u

(* The witness h copies x as long as b holds; afterwards it performs the   *)
(* fair action, if it is enabled, at every step of the clock t (or of x).  *)
R == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : u[1],
       Update <- LAMBDA u, w, h : IF w[2] THEN w[1] ELSE Nxt(h)
Rec(x,b,t,h) == R!History(<<x,b,t>>, h)

InvB(x,b,h) == b \in BOOLEAN /\ (b => h = x)
NextAll(x,b,t,h) ==
  /\ [Next(x, x')]_x
  /\ [b = TRUE /\ b' = FALSE]_b
  /\ [R!HistoryNext(<<x,b,t>>, h)]_<<h, <<x,b,t>>>>

LEMMA Core ==
  ASSUME NEW VARIABLE x, NEW VARIABLE b, NEW VARIABLE t, NEW VARIABLE h
  PROVE  S(x) /\ Cut(b) /\ C!Clock(t) /\ Rec(x,b,t,h)
           => S(h) /\ LW(h) /\ LS(h) /\ [](b => h = x)
<1>. USE DEF C!ClockNext, R!HistoryInit, R!HistoryNext
<1>1. Init(x) /\ b = TRUE /\ R!HistoryInit(<<x,b,t>>, h) => Init(h) /\ InvB(x,b,h)  BY DEF InvB
<1>2. InvB(x,b,h) => (b => h = x)  BY DEF InvB
<1>3. InvB(x,b,h) /\ NextAll(x,b,t,h) => InvB(x,b,h)'  BY DEF InvB, NextAll
<1>4. InvB(x,b,h) /\ NextAll(x,b,t,h) => [Next(h, h')]_h
  BY SubAction DEF InvB, NextAll, Nxt, En
<1>5. InvB(x,b,h) /\ b = FALSE /\ NextAll(x,b,t,h) => (b = FALSE)'
  BY DEF InvB, NextAll
<1>6. InvB(x,b,h) /\ NextAll(x,b,t,h) /\ b = FALSE /\ En(h) /\ <<C!ClockNext(t)>>_t
        => <<Act(h)>>_h
  BY DEF InvB, NextAll, Nxt, En, Act
<1>7. InvB(x,b,h) /\ NextAll(x,b,t,h) /\ b = FALSE /\ En(h)
        => En(h)' \/ <<Act(h)>>_h
  BY DEF InvB, NextAll, Nxt, En, Act
<1>9. S(x) /\ Cut(b) /\ Rec(x,b,t,h) => [][NextAll(x,b,t,h)]_<<h, <<x,b,t>>>>
  <2>1. /\ [Next(x, x')]_x
        /\ [b = TRUE /\ b' = FALSE]_b
        /\ [R!HistoryNext(<<x,b,t>>, h)]_<<h, <<x,b,t>>>>
        => [NextAll(x,b,t,h)]_<<h, <<x,b,t>>>>
    BY DEF NextAll
  <2>. QED BY <2>1, PTL DEF S, Cut, Rec, R!History
<1>10. [NextAll(x,b,t,h)]_<<h, <<x,b,t>>>> => NextAll(x,b,t,h)  BY DEF NextAll
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, PTL
     DEF S, LW, LS, Cut, C!Clock, Rec, R!History

THEOREM EnabledAct ==
  ASSUME NEW VARIABLE z
  PROVE  (ENABLED <<Act(z)>>_z) <=> En(z)
BY ExpandENABLED DEF En, Act

THEOREM Fairness ==
  ASSUME NEW VARIABLE z
  PROVE  (LW(z) <=> WF_z(Act(z))) /\ (LS(z) <=> SF_z(Act(z)))
BY EnabledAct, PTL DEF LW, LS

(* S => C(S /\ LW /\ LS): the fairness conditions add no safety constraint *)
THEOREM MachineClosed ==
  ASSUME NEW VARIABLE x
  PROVE  S(x) => CL(x)
<1>1. ASSUME S(x)
      PROVE  \AA b : Cut(b) => \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
  <2>1. ASSUME NEW VARIABLE b
        PROVE  Cut(b) => \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
    <3>1. ASSUME Cut(b)
          PROVE  \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
      <4>1. \EE t : C!Clock(t)
        BY C!ClockExists
      <4>2. ASSUME NEW VARIABLE t, C!Clock(t)
            PROVE  \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
        <5>1. \EE h : Rec(x,b,t,h)
          BY R!HistoryExists, AAElim DEF Rec
        <5>2. ASSUME NEW VARIABLE h, Rec(x,b,t,h)
              PROVE  \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
          <6>1. S(h) /\ LW(h) /\ LS(h) /\ [](b => h = x)
            BY <1>1, <3>1, <4>2, <5>2, Core, PTL
          <6>. QED BY <6>1, EEIntro
        <5>. QED BY <5>1, <5>2, EEElim
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, PTL
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CL

-----------------------------------------------------------------------------
(* C(S) => S: S is a safety property.  The cut is chosen by the proof: c   *)
(* records that x has violated S (history variable), and b falls at the    *)
(* first step of the clock after that, so that the offending step lies     *)
(* inside the prefix.  This needs no assumption on Init, Next and A.       *)

B == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : ~Init(u[1]),
       Update <- LAMBDA u, w, c : c \/ (w[1] # u[1] /\ ~Next(u[1], w[1]))
F == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : TRUE,
       Update <- LAMBDA u, w, b : b /\ ~u[3]
Bad(x,t,c)    == B!History(<<x,t>>, c)
Fall(x,t,c,b) == F!History(<<x,t,c>>, b)

Step(x,t,c,b) ==
  /\ [C!ClockNext(t)]_t
  /\ [B!HistoryNext(<<x,t>>, c)]_<<c, <<x,t>>>>
  /\ [F!HistoryNext(<<x,t,c>>, b)]_<<b, <<x,t,c>>>>
Inw(c,b) == c \in BOOLEAN /\ b \in BOOLEAN /\ (~c => b)

LEMMA Aux ==
  ASSUME NEW VARIABLE x, NEW VARIABLE t, NEW VARIABLE c, NEW VARIABLE b
  PROVE  C!Clock(t) /\ Bad(x,t,c) /\ Fall(x,t,c,b)
           => /\ []Inw(c,b)
              /\ [][Step(x,t,c,b)]_<<x, t, c, b>>
              /\ (c = ~Init(x)) /\ (b = TRUE)
<1>. USE DEF C!ClockNext, B!HistoryInit, B!HistoryNext, F!HistoryInit, F!HistoryNext
<1>1. B!HistoryInit(<<x,t>>, c) /\ F!HistoryInit(<<x,t,c>>, b)
        => Inw(c,b) /\ (c = ~Init(x)) /\ b = TRUE  BY DEF Inw
<1>2. Inw(c,b) /\ [Step(x,t,c,b)]_<<x, t, c, b>> => Inw(c,b)'  BY DEF Inw, Step
<1>3. /\ [C!ClockNext(t)]_t
      /\ [B!HistoryNext(<<x,t>>, c)]_<<c, <<x,t>>>>
      /\ [F!HistoryNext(<<x,t,c>>, b)]_<<b, <<x,t,c>>>>
      => [Step(x,t,c,b)]_<<x, t, c, b>>
  BY DEF Step
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF C!Clock, Bad, Fall, B!History, F!History

(* if x violates S then b is a cut *)
LEMMA CutOrSafe ==
  ASSUME NEW VARIABLE x, NEW VARIABLE t, NEW VARIABLE c, NEW VARIABLE b
  PROVE  C!Clock(t) /\ Bad(x,t,c) /\ Fall(x,t,c,b) => Cut(b) \/ S(x)
<1>. USE DEF C!ClockNext, B!HistoryNext, F!HistoryNext
<1>1. Inw(c,b) /\ [Step(x,t,c,b)]_<<x, t, c, b>> => [b = TRUE /\ b' = FALSE]_b
  BY DEF Inw, Step
<1>2. Inw(c,b) /\ c /\ [Step(x,t,c,b)]_<<x, t, c, b>> => c'
  BY DEF Inw, Step
<1>3. Inw(c,b) /\ c /\ [Step(x,t,c,b)]_<<x, t, c, b>> /\ <<C!ClockNext(t)>>_t => (b = FALSE)'
  BY DEF Inw, Step
<1>4. ~c /\ c = ~Init(x) => Init(x)  OBVIOUS
<1>5. Inw(c,b) /\ ~c' /\ [Step(x,t,c,b)]_<<x, t, c, b>> => [Next(x, x')]_x
  BY DEF Inw, Step
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, Aux, PTL DEF C!Clock, Cut, S

(* a behavior of S that agrees with x on the prefix shows that x never
   violates S *)
LEMMA SafeCore ==
  ASSUME NEW VARIABLE x, NEW VARIABLE t, NEW VARIABLE c, NEW VARIABLE b,
         NEW VARIABLE g
  PROVE  C!Clock(t) /\ Bad(x,t,c) /\ Fall(x,t,c,b) /\ S(g) /\ [](b => g = x) => S(x)
<1>. USE DEF C!ClockNext, B!HistoryNext, F!HistoryNext
<1>1. b = TRUE /\ Init(g) /\ (b => g = x) /\ c = ~Init(x) => ~c /\ Init(x)  OBVIOUS
<1>2. Inw(c,b) /\ ~c /\ [Step(x,t,c,b)]_<<x, t, c, b>> /\ [Next(g, g')]_g
        /\ (b => g = x) /\ (b => g = x)'
      => ~c' /\ [Next(x, x')]_x
  BY DEF Inw, Step
<1>. QED BY <1>1, <1>2, Aux, PTL DEF S

THEOREM ClosureSafe ==
  ASSUME NEW VARIABLE x
  PROVE  CLS(x) => S(x)
<1>1. ASSUME CLS(x) PROVE S(x)
  <2>1. \EE t : C!Clock(t)
    BY C!ClockExists
  <2>2. ASSUME NEW VARIABLE t, C!Clock(t) PROVE S(x)
    <3>1. \EE c : Bad(x,t,c)
      BY B!HistoryExists, AAElim DEF Bad
    <3>2. ASSUME NEW VARIABLE c, Bad(x,t,c) PROVE S(x)
      <4>1. \EE b : Fall(x,t,c,b)
        BY F!HistoryExists, AAElim DEF Fall
      <4>2. ASSUME NEW VARIABLE b, Fall(x,t,c,b) PROVE S(x)
        <5>1. Cut(b) => \EE y : S(y) /\ [](b => y = x)
          BY <1>1, AAElim DEF CLS
        <5>2. Cut(b) \/ S(x)
          BY <2>2, <3>2, <4>2, CutOrSafe, PTL
        <5>3. ASSUME NEW VARIABLE g, S(g) /\ [](b => g = x) PROVE S(x)
          BY <2>2, <3>2, <4>2, <5>3, SafeCore, PTL
        <5>4. (\EE y : S(y) /\ [](b => y = x)) => S(x)
          BY <5>3, EEElim
        <5>. QED BY <5>1, <5>2, <5>4, PTL
      <4>. QED BY <4>1, <4>2, EEElim
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, PTL

(* C is monotone: C(S /\ LW /\ LS) => C(S) *)
LEMMA Weaken ==
  ASSUME NEW VARIABLE x
  PROVE  CL(x) => CLS(x)
<1>1. ASSUME CL(x) PROVE \AA b : Cut(b) => \EE y : S(y) /\ [](b => y = x)
  <2>1. ASSUME NEW VARIABLE b, Cut(b) PROVE \EE y : S(y) /\ [](b => y = x)
    <3>1. Cut(b) => \EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x)
      BY <1>1, AAElim DEF CL
    <3>2. ASSUME NEW VARIABLE g, S(g) /\ LW(g) /\ LS(g) /\ [](b => g = x)
          PROVE  \EE y : S(y) /\ [](b => y = x)
      BY <3>2, EEIntro
    <3>3. (\EE y : S(y) /\ LW(y) /\ LS(y) /\ [](b => y = x))
            => \EE y : S(y) /\ [](b => y = x)
      BY <3>2, EEElim
    <3>. QED BY <2>1, <3>1, <3>3, PTL
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CLS

(* the pair (S, LW /\ LS) is machine closed, and S is a safety property *)
THEOREM MachineClosure ==
  ASSUME NEW VARIABLE x
  PROVE  S(x) <=> CL(x)
BY MachineClosed, ClosureSafe, Weaken, PTL

(* The same theorem in closed form.  This is the form to cite from another *)
(* module: AAElim instantiates it with any declared variable, whereas PTL  *)
(* uses the theorem above only for a NEW VARIABLE that is also named x.    *)
THEOREM MachineClosureAA == \AA x : S(x) <=> CL(x)
BY MachineClosure, AAIntro
=============================================================================
