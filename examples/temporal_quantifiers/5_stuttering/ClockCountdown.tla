--------------------------- MODULE ClockCountdown ---------------------------
(* A clock and a history variable: a hidden counter that runs WHEN the      *)
(* visible variable x does not change.  Unlike a stuttering variable it     *)
(* never delays x: a change of x resets the counter s below.                *)
(*   Countdown      s starts at N, is reset to N when x changes, decreases  *)
(*                  otherwise, and reaches 0 if x eventually stops          *)
(*   HaltForever    the "infinite stuttering" of section 5.4 of "Auxiliary  *)
(*                  Variables in TLA+" (Lamport and Merz):                  *)
(*                  x halts after one step, the internal y runs forever     *)
EXTENDS Naturals, NaturalsInduction, TLAPS
VARIABLE x

C == INSTANCE AuxClock
-----------------------------------------------------------------------------
Halt     == x = 0 /\ [][x = 0 /\ x' = 1]_x
Run(y)   == /\ x = 0 /\ y = 0
            /\ [][ \/ x = 0 /\ x' = 1 /\ y' = y
                   \/ x' = x /\ y' = y + 1 ]_<<x, y>>
            /\ []<><<y' = y + 1>>_y

T == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : 0,
       Update <- LAMBDA u, w, h : IF w[1] = u[1] THEN h + 1 ELSE h

THEOREM HaltForever == Halt => \EE y : Run(y)
<1>1. \EE t : C!Clock(t)  BY C!ClockExists
<1>2. ASSUME NEW VARIABLE t PROVE Halt /\ C!Clock(t) => \EE y : Run(y)
  <2>1. \EE h : T!History(<<x, t>>, h)  BY T!HistoryExists, AAElim
  <2>2. ASSUME NEW VARIABLE h
        PROVE  Halt /\ C!Clock(t) /\ T!History(<<x, t>>, h) => \EE y : Run(y)
    <3> DEFINE Tk == T!HistoryNext(<<x, t>>, h)
               I  == h \in Nat /\ x \in {0, 1}
    <3>1. T!HistoryInit(<<x, t>>, h) => h = 0 /\ (x = 0 => I)  BY DEF T!HistoryInit
    <3>2. I /\ [x = 0 /\ x' = 1]_x /\ [Tk]_<<h, <<x, t>>>> => I'
      BY DEF T!HistoryNext
    <3>3. I /\ [x = 0 /\ x' = 1]_x /\ [Tk]_<<h, <<x, t>>>>
            => [ \/ x = 0 /\ x' = 1 /\ h' = h
                 \/ x' = x /\ h' = h + 1 ]_<<x, h>>
      BY DEF T!HistoryNext
    <3>4. x = 1 /\ [x = 0 /\ x' = 1]_x => (x = 1)'  OBVIOUS
    <3>5. ~(x = 1) /\ ~(x = 1)' /\ I /\ I' /\ [Tk]_<<h, <<x, t>>>>
            /\ <<C!ClockNext(t)>>_t => <<h' = h + 1>>_h
      BY DEF T!HistoryNext, C!ClockNext
    <3>6. x = 1 /\ (x = 1)' /\ I /\ [Tk]_<<h, <<x, t>>>>
            /\ <<C!ClockNext(t)>>_t => <<h' = h + 1>>_h
      BY DEF T!HistoryNext, C!ClockNext
    <3> HIDE DEF Tk, I
    <3>7. SUFFICES ASSUME Halt /\ C!Clock(t) /\ T!History(<<x, t>>, h)
                   PROVE  \EE y : Run(y)
      OBVIOUS
    <3>8. Halt /\ C!Clock(t) /\ T!History(<<x, t>>, h) => Run(h)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, PTL
         DEF Halt, C!Clock, T!History, Run, Tk
    <3>9. Run(h)  BY <3>7, <3>8, PTL
    <3> QED BY <3>9, EEIntro
  <2> QED BY <2>1, <2>2, EEElim
<1> QED BY <1>1, <1>2, EEElim
-----------------------------------------------------------------------------
CONSTANT N
Down(s) == /\ s = N
           /\ [][ \/ x' # x /\ s' = N
                  \/ x' = x /\ s # 0 /\ s' = s - 1 ]_<<s, x>>
           /\ <>[][FALSE]_x => <>(s = 0)

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : N,
       Update <- LAMBDA u, w, h : IF w[1] # u[1] THEN N
                                  ELSE IF h # 0 THEN h - 1 ELSE h

THEOREM Countdown == ASSUME N \in Nat PROVE \EE s : Down(s)
<1>1. \EE t : C!Clock(t)  BY C!ClockExists
<1>2. ASSUME NEW VARIABLE t PROVE C!Clock(t) => \EE s : Down(s)
  <2>1. \EE h : H!History(<<x, t>>, h)  BY H!HistoryExists, AAElim
  <2>2. ASSUME NEW VARIABLE h PROVE C!Clock(t) /\ H!History(<<x, t>>, h) => \EE s : Down(s)
    <3> DEFINE A == H!HistoryNext(<<x, t>>, h)
               Quiet == /\ [][A]_<<h, <<x, t>>>> /\ [][FALSE]_x
                        /\ []<><<C!ClockNext(t)>>_t
               Ends(n) == [](Quiet /\ h \in 0..n => <>(h = 0))
    <3>1. H!HistoryInit(<<x, t>>, h) => h = N /\ h \in 0..N  BY DEF H!HistoryInit
    <3>2. h \in 0..N /\ [A]_<<h, <<x, t>>>> => (h \in 0..N)'
      BY DEF H!HistoryNext
    <3>3. [A]_<<h, <<x, t>>>>
            => [ \/ x' # x /\ h' = N
                 \/ x' = x /\ h # 0 /\ h' = h - 1 ]_<<h, x>>
      BY DEF H!HistoryNext
    (* the counter reaches 0 when x is quiet: induction on a bound *)
    <3>4. Ends(0)
      <4>1. h \in 0..0 => h = 0  OBVIOUS
      <4> QED BY <4>1, PTL
    <3>5. ASSUME NEW CONSTANT n, n \in Nat PROVE Ends(n) => Ends(n+1)
      <4>1. h \in 0..(n+1) => h \in 0..n \/ h = n+1  BY <3>5
      <4>2. h = n+1 /\ [A]_<<h, <<x, t>>>> /\ [FALSE]_x
              => (h = n+1)' \/ (h \in 0..n)'
        BY <3>5 DEF H!HistoryNext, C!ClockNext
      <4>3. h = n+1 /\ [A]_<<h, <<x, t>>>> /\ [FALSE]_x /\ <<C!ClockNext(t)>>_t
              => (h \in 0..n)'
        BY <3>5 DEF H!HistoryNext, C!ClockNext
      <4> HIDE DEF A
      <4> QED BY <4>1, <4>2, <4>3, PTL
    <3>6. Ends(N)
      <4> HIDE DEF Ends
      <4>1. \A n \in Nat : Ends(n) => Ends(n+1)  BY <3>5
      <4>2. \A n \in Nat : Ends(n)
        BY <3>4, <4>1, NatInduction, IsaM("blast")
      <4> QED BY <4>2
    <3> HIDE DEF A
    <3>7. C!Clock(t) /\ H!History(<<x, t>>, h) => Down(h)
      BY <3>1, <3>2, <3>3, <3>6, PTL DEF C!Clock, H!History, Down, A
    <3>8. SUFFICES ASSUME C!Clock(t) /\ H!History(<<x, t>>, h) PROVE \EE s : Down(s)
      OBVIOUS
    <3>9. Down(h)  BY <3>7, <3>8, PTL
    <3> QED BY <3>9, EEIntro
  <2> QED BY <2>1, <2>2, EEElim
<1> QED BY <1>1, <1>2, EEElim
=============================================================================
