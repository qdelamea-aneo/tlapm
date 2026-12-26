--------------------------- MODULE ClockCountdown ---------------------------
(* What EEClock + EEHistory give in place of a stuttering variable: a       *)
(* counter s that counts down while x stutters, but only WHEN x stutters:   *)
(* a change of x is never delayed, it resets the counter.                   *)
(*   Countdown      s starts at N, is reset to N when x changes, decreases  *)
(*                  otherwise, and reaches 0 if x eventually stops          *)
(*   HaltForever    the "infinite stuttering" of section 5.4 of the paper:  *)
(*                  x halts after one step, the internal y runs forever     *)
EXTENDS Naturals, NaturalsInduction, TLAPS
VARIABLE x

Clock(t) == (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t
-----------------------------------------------------------------------------
Halt     == x = 0 /\ [][x = 0 /\ x' = 1]_x
Run(y)   == /\ x = 0 /\ y = 0
            /\ [][ \/ x = 0 /\ x' = 1 /\ y' = y
                   \/ x' = x /\ y' = y + 1 ]_<<x, y>>
            /\ []<><<y' = y + 1>>_y

Ticks(t, h) == /\ h = 0
               /\ [][/\ <<x, t>>' # <<x, t>>
                     /\ h' = IF x' = x THEN h + 1 ELSE h]_<<h, <<x, t>>>>

THEOREM HaltForever == Halt => \EE y : Run(y)
<1>1. \EE t : Clock(t)  BY EEClock
<1>2. ASSUME NEW VARIABLE t PROVE Halt /\ Clock(t) => \EE y : Run(y)
  <2>1. \EE h : Ticks(t, h)  BY EEHistory
  <2>2. ASSUME NEW VARIABLE h
        PROVE  Halt /\ Clock(t) /\ Ticks(t, h) => \EE y : Run(y)
    <3> DEFINE Tk == /\ <<x, t>>' # <<x, t>>
                     /\ h' = IF x' = x THEN h + 1 ELSE h
               I  == h \in Nat /\ x \in {0, 1}
    <3>1. x = 0 /\ h = 0 => I  OBVIOUS
    <3>2. I /\ [x = 0 /\ x' = 1]_x /\ [Tk]_<<h, <<x, t>>>> => I'
      OBVIOUS
    <3>3. I /\ [x = 0 /\ x' = 1]_x /\ [Tk]_<<h, <<x, t>>>>
            => [ \/ x = 0 /\ x' = 1 /\ h' = h
                 \/ x' = x /\ h' = h + 1 ]_<<x, h>>
      OBVIOUS
    <3>4. x = 1 /\ [x = 0 /\ x' = 1]_x => (x = 1)'  OBVIOUS
    <3>5. ~(x = 1) /\ ~(x = 1)' /\ I /\ I' /\ [Tk]_<<h, <<x, t>>>>
            /\ <<t' = ~t>>_t => <<h' = h + 1>>_h
      OBVIOUS
    <3>6. x = 1 /\ (x = 1)' /\ I /\ [Tk]_<<h, <<x, t>>>>
            /\ <<t' = ~t>>_t => <<h' = h + 1>>_h
      OBVIOUS
    <3> HIDE DEF Tk, I
    <3>7. SUFFICES ASSUME Halt /\ Clock(t) /\ Ticks(t, h)
                   PROVE  \EE y : Run(y)
      OBVIOUS
    <3>8. Halt /\ Clock(t) /\ Ticks(t, h) => Run(h)
      BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, PTL
         DEF Halt, Clock, Ticks, Run, Tk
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

Hist(t, h) == /\ h = N
              /\ [][/\ <<x, t>>' # <<x, t>>
                    /\ h' = IF x' # x THEN N
                            ELSE IF h # 0 THEN h - 1 ELSE h]_<<h, <<x, t>>>>

THEOREM Countdown == ASSUME N \in Nat PROVE \EE s : Down(s)
<1>1. \EE t : Clock(t)  BY EEClock
<1>2. ASSUME NEW VARIABLE t PROVE Clock(t) => \EE s : Down(s)
  <2>1. \EE h : Hist(t, h)  BY EEHistory
  <2>2. ASSUME NEW VARIABLE h PROVE Clock(t) /\ Hist(t, h) => \EE s : Down(s)
    <3> DEFINE A == /\ <<x, t>>' # <<x, t>>
                    /\ h' = IF x' # x THEN N
                            ELSE IF h # 0 THEN h - 1 ELSE h
               Quiet == /\ [][A]_<<h, <<x, t>>>> /\ [][FALSE]_x
                        /\ []<><<t' = ~t>>_t
               Ends(n) == [](Quiet /\ h \in 0..n => <>(h = 0))
    <3>1. h = N => h \in 0..N  OBVIOUS
    <3>2. h \in 0..N /\ [A]_<<h, <<x, t>>>> => (h \in 0..N)'  OBVIOUS
    <3>3. [A]_<<h, <<x, t>>>>
            => [ \/ x' # x /\ h' = N
                 \/ x' = x /\ h # 0 /\ h' = h - 1 ]_<<h, x>>
      OBVIOUS
    (* the counter reaches 0 when x is quiet: induction on a bound *)
    <3>4. Ends(0)
      <4>1. h \in 0..0 => h = 0  OBVIOUS
      <4> QED BY <4>1, PTL
    <3>5. ASSUME NEW CONSTANT n, n \in Nat PROVE Ends(n) => Ends(n+1)
      <4>1. h \in 0..(n+1) => h \in 0..n \/ h = n+1  BY <3>5
      <4>2. h = n+1 /\ [A]_<<h, <<x, t>>>> /\ [FALSE]_x
              => (h = n+1)' \/ (h \in 0..n)'
        BY <3>5
      <4>3. h = n+1 /\ [A]_<<h, <<x, t>>>> /\ [FALSE]_x /\ <<t' = ~t>>_t
              => (h \in 0..n)'
        BY <3>5
      <4> HIDE DEF A
      <4> QED BY <4>1, <4>2, <4>3, PTL
    <3>6. Ends(N)
      <4> HIDE DEF Ends
      <4>1. \A n \in Nat : Ends(n) => Ends(n+1)  BY <3>5
      <4>2. \A n \in Nat : Ends(n)
        BY <3>4, <4>1, NatInduction, IsaM("blast")
      <4> QED BY <4>2
    <3> HIDE DEF A
    <3>7. Clock(t) /\ Hist(t, h) => Down(h)
      BY <3>1, <3>2, <3>3, <3>6, PTL DEF Clock, Hist, Down, A
    <3>8. SUFFICES ASSUME Clock(t) /\ Hist(t, h) PROVE \EE s : Down(s)
      OBVIOUS
    <3>9. Down(h)  BY <3>7, <3>8, PTL
    <3> QED BY <3>9, EEIntro
  <2> QED BY <2>1, <2>2, EEElim
<1> QED BY <1>1, <1>2, EEElim
=============================================================================
