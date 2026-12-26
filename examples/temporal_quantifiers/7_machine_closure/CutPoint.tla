------------------------------ MODULE CutPoint ------------------------------
(***************************************************************************)
(* A tool for proving that a pair is NOT machine closed: if a state        *)
(* satisfying D occurs, then there is a cut b whose prefix contains such a *)
(* state.  D is a constant operator: D(u) for "the state u is doomed".     *)
(***************************************************************************)
EXTENDS TLAPS
CONSTANT D(_)

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
C == INSTANCE AuxClock

(* b falls at the first step (of x or of the clock t) after a state        *)
(* satisfying D                                                            *)
F == INSTANCE AuxHistory WITH Init   <- LAMBDA u : TRUE,
                              Update <- LAMBDA u, w, b : b /\ ~D(u[1])
Fall(x,t,b) == F!History(<<x,t>>, b)
Step(x,t,b) ==
  /\ [C!ClockNext(t)]_t
  /\ [F!HistoryNext(<<x,t>>, b)]_<<b, <<x,t>>>>

LEMMA Core ==
  ASSUME NEW VARIABLE x, NEW VARIABLE t, NEW VARIABLE b
  PROVE  C!Clock(t) /\ Fall(x,t,b) /\ <>D(x) => Cut(b) /\ <>(b /\ D(x))
<1>. USE DEF C!ClockNext, F!HistoryInit, F!HistoryNext
<1>1. b = TRUE => b \in BOOLEAN /\ b  OBVIOUS
<1>2. b \in BOOLEAN /\ Step(x,t,b) => (b \in BOOLEAN)' /\ [b = TRUE /\ b' = FALSE]_b
  BY DEF Step
<1>3. b \in BOOLEAN /\ b /\ ~D(x) /\ Step(x,t,b) => b'
  BY DEF Step
<1>4. b \in BOOLEAN /\ b /\ D(x) /\ Step(x,t,b) => (b = FALSE)' \/ (b /\ D(x))'
  BY DEF Step
<1>5. b \in BOOLEAN /\ b /\ D(x) /\ Step(x,t,b) /\ <<C!ClockNext(t)>>_t => (b = FALSE)'
  BY DEF Step
<1>6. C!Clock(t) /\ Fall(x,t,b) => [][Step(x,t,b)]_<<x,t,b>>
  <2>1. /\ [C!ClockNext(t)]_t
        /\ [F!HistoryNext(<<x,t>>, b)]_<<b, <<x,t>>>>
        => [Step(x,t,b)]_<<x,t,b>>
    BY DEF Step
  <2>. QED BY <2>1, PTL DEF C!Clock, Fall, F!History
<1>7. [Step(x,t,b)]_<<x,t,b>> => Step(x,t,b)  BY DEF Step
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, PTL DEF C!Clock, Fall, F!History, Cut

THEOREM CutAt ==
  ASSUME NEW VARIABLE x
  PROVE  <>D(x) => \EE b : Cut(b) /\ <>(b /\ D(x))
<1>1. ASSUME <>D(x) PROVE \EE b : Cut(b) /\ <>(b /\ D(x))
  <2>1. \EE t : C!Clock(t)
    BY C!ClockExists
  <2>2. ASSUME NEW VARIABLE t, C!Clock(t) PROVE \EE b : Cut(b) /\ <>(b /\ D(x))
    <3>1. \EE c : Fall(x,t,c)
      BY F!HistoryExists, AAElim DEF Fall
    <3>2. ASSUME NEW VARIABLE b, Fall(x,t,b) PROVE \EE c : Cut(c) /\ <>(c /\ D(x))
      <4>1. Cut(b) /\ <>(b /\ D(x))
        BY <1>1, <2>2, <3>2, Core, PTL
      <4>. QED BY <4>1, EEIntro
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, PTL

(* closed form, to be cited from another module and used with AAElim *)
THEOREM CutAtAA == \AA x : <>D(x) => \EE b : Cut(b) /\ <>(b /\ D(x))
BY CutAt, AAIntro
=============================================================================
