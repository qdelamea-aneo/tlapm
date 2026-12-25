---------------------------- MODULE TwoStageFIFO ----------------------------
(* TwoStage => FIFO: hidden variables on both sides.  Every operator and    *)
(* every lemma has the hidden variables as explicit parameters.             *)
EXTENDS HiddenSpecs

qbar(reg, buf) == IF reg = << >> THEN buf ELSE Append(buf, reg[1])

TwoStageTypeOK(reg, buf) ==
  /\ in \in Chan /\ out \in Chan
  /\ reg \in {<< >>} \cup {<<m>> : m \in Message}
  /\ buf \in Seq(Message) /\ Len(buf) <= N

USE DEF Mid!InChan!TypeInvariant, Mid!InChan!Init, Mid!InChan!Send, Mid!InChan!Rcv,
        Mid!OutChan!TypeInvariant, Mid!OutChan!Init, Mid!OutChan!Send, Mid!OutChan!Rcv
USE DEF High!InChan!TypeInvariant, High!InChan!Init, High!InChan!Send, High!InChan!Rcv,
        High!OutChan!TypeInvariant, High!OutChan!Init, High!OutChan!Send, High!OutChan!Rcv

LEMMA TwoStageTyping ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE buf
  PROVE  Mid(reg, buf)!Spec => []TwoStageTypeOK(reg, buf)
<1>1. Mid(reg, buf)!Init => TwoStageTypeOK(reg, buf)  BY NPos DEF Mid!Init, TwoStageTypeOK, Chan
<1>2. TwoStageTypeOK(reg, buf) /\ [Mid(reg, buf)!Next]_(Mid(reg, buf)!vars)
        => TwoStageTypeOK(reg, buf)'
  <2> SUFFICES ASSUME TwoStageTypeOK(reg, buf), [Mid(reg, buf)!Next]_(Mid(reg, buf)!vars)
               PROVE  TwoStageTypeOK(reg, buf)'
    OBVIOUS
  <2> USE NPos DEF TwoStageTypeOK, Chan
  <2>1. ASSUME NEW msg \in Message, Mid(reg, buf)!SSend(msg)
        PROVE  TwoStageTypeOK(reg, buf)'
    BY <2>1 DEF Mid!SSend
  <2>2. CASE Mid(reg, buf)!BufRcv    BY <2>2 DEF Mid!BufRcv
  <2>3. CASE Mid(reg, buf)!Transfer  BY <2>3 DEF Mid!Transfer
  <2>4. CASE Mid(reg, buf)!BufSend   BY <2>4 DEF Mid!BufSend
  <2>5. CASE Mid(reg, buf)!RRcv      BY <2>5 DEF Mid!RRcv
  <2>6. CASE UNCHANGED Mid(reg, buf)!vars  BY <2>6 DEF Mid!vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Mid!Next
<1> QED BY <1>1, <1>2, PTL DEF Mid!Spec

LEMMA TwoStageRefinement ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE buf, NEW VARIABLE q
  PROVE  Mid(reg, buf)!Spec /\ [](q = qbar(reg, buf)) => High(q)!Spec
(* safety: initial condition and step simulation *)
<1>1. Mid(reg, buf)!Init /\ q = qbar(reg, buf) => High(q)!Init
  BY DEF Mid!Init, qbar, High!Init
<1> DEFINE Ctx == TwoStageTypeOK(reg, buf) /\ q = qbar(reg, buf) /\ (q = qbar(reg, buf))'
<1>2. Ctx /\ Mid(reg, buf)!BufRcv => <<High(q)!BufRcv>>_(High(q)!vars)
  BY NPos DEF Mid!BufRcv, TwoStageTypeOK, Chan, qbar, High!BufRcv, High!vars
<1>3. Ctx /\ Mid(reg, buf)!BufSend => <<High(q)!BufSend>>_(High(q)!vars)
  BY NPos DEF Mid!BufSend, TwoStageTypeOK, Chan, qbar, High!BufSend, High!vars
<1>4. Ctx /\ Mid(reg, buf)!Transfer => UNCHANGED High(q)!vars
  BY NPos DEF Mid!Transfer, TwoStageTypeOK, qbar, High!vars
<1>5. Ctx /\ [Mid(reg, buf)!Next]_(Mid(reg, buf)!vars) => [High(q)!Next]_(High(q)!vars)
  <2>1. ASSUME Ctx, NEW msg \in Message, Mid(reg, buf)!SSend(msg)
        PROVE  High(q)!SSend(msg)
    BY <2>1 DEF Mid!SSend, qbar, High!SSend
  <2>2. Ctx /\ Mid(reg, buf)!RRcv => High(q)!RRcv
    BY DEF Mid!RRcv, qbar, High!RRcv
  <2>3. Ctx /\ UNCHANGED Mid(reg, buf)!vars => UNCHANGED High(q)!vars
    BY DEF Mid!vars, qbar, High!vars
  <2> QED BY <2>1, <2>2, <2>3, <1>2, <1>3, <1>4 DEF Mid!Next, High!Next
(* enabledness: what the abstract conditions mean ... *)
<1>6. High(q)!EnRcv => in.rdy # in.ack /\ Len(q) < N + 1
  BY ExpandENABLED DEF High!EnRcv, High!BufRcv, High!vars
<1>7. High(q)!EnSend => out.rdy = out.ack /\ q # << >>
  BY ExpandENABLED DEF High!EnSend, High!BufSend, High!vars
(* ... and which concrete action they enable *)
<1>8. TwoStageTypeOK(reg, buf) /\ in.rdy # in.ack /\ reg = << >> => Mid(reg, buf)!EnRcv
  BY ExpandENABLED DEF Mid!EnRcv, Mid!BufRcv, Mid!vars
<1>9. TwoStageTypeOK(reg, buf) /\ ~(reg = << >>) /\ Len(buf) < N => Mid(reg, buf)!EnTrans
  BY ExpandENABLED DEF Mid!EnTrans, Mid!Transfer, Mid!vars
<1>10. TwoStageTypeOK(reg, buf) /\ out.rdy = out.ack /\ ~(buf = << >>) => Mid(reg, buf)!EnSend
  <2>1. ASSUME TwoStageTypeOK(reg, buf), ~(buf = << >>) PROVE Tail(buf) # buf
    BY <2>1 DEF TwoStageTypeOK
  <2> QED BY <2>1, ExpandENABLED DEF Mid!EnSend, Mid!BufSend, Mid!vars
<1>11. TwoStageTypeOK(reg, buf) /\ q = qbar(reg, buf) /\ High(q)!EnRcv /\ ~(reg = << >>) => Len(buf) < N
  BY <1>6, NPos DEF TwoStageTypeOK, qbar
<1>12. TwoStageTypeOK(reg, buf) /\ q = qbar(reg, buf) /\ High(q)!EnSend /\ buf = << >>
         => ~(reg = << >>) /\ Len(buf) < N
  BY <1>7, NPos DEF TwoStageTypeOK, qbar
(* progress of the register and of the queue *)
<1>13. Mid(reg, buf)!Transfer => (reg = << >>)'
  BY DEF Mid!Transfer
<1>14. TwoStageTypeOK(reg, buf) /\ reg = << >> /\ [Mid(reg, buf)!Next]_(Mid(reg, buf)!vars)
         => (reg = << >>)' \/ Mid(reg, buf)!BufRcv
  BY DEF Mid!Next, Mid!vars, Mid!SSend, Mid!Transfer, Mid!BufSend, Mid!RRcv
<1>15. TwoStageTypeOK(reg, buf) /\ Mid(reg, buf)!Transfer => (~(buf = << >>))'
  BY DEF Mid!Transfer, TwoStageTypeOK
<1>16. TwoStageTypeOK(reg, buf) /\ ~(buf = << >>) /\ [Mid(reg, buf)!Next]_(Mid(reg, buf)!vars)
         => (~(buf = << >>))' \/ Mid(reg, buf)!BufSend
  BY DEF Mid!Next, Mid!vars, Mid!SSend, Mid!BufRcv, Mid!Transfer, Mid!RRcv, TwoStageTypeOK
<1>17. Mid(reg, buf)!Spec => []TwoStageTypeOK(reg, buf)  BY TwoStageTyping, PTL
(* the two fairness conditions *)
<1>18. Mid(reg, buf)!Spec /\ [](q = qbar(reg, buf)) =>
         ([]<>~High(q)!EnRcv \/ []<><<High(q)!BufRcv>>_(High(q)!vars))
  BY <1>2, <1>6, <1>8, <1>9, <1>11, <1>13, <1>14, <1>17, PTL
  DEF Mid!Spec, Mid!EnRcv, Mid!EnTrans
<1>19. Mid(reg, buf)!Spec /\ [](q = qbar(reg, buf)) =>
         ([]<>~High(q)!EnSend \/ []<><<High(q)!BufSend>>_(High(q)!vars))
  BY <1>3, <1>7, <1>9, <1>10, <1>12, <1>15, <1>16, <1>17, PTL
  DEF Mid!Spec, Mid!EnTrans, Mid!EnSend
<1> QED
  BY <1>1, <1>5, <1>17, <1>18, <1>19, PTL
  DEF Mid!Spec, High!Spec, High!EnRcv, High!EnSend

THEOREM TwoStageImplementsFIFO == TwoStage => FIFO
<1>1. ASSUME NEW VARIABLE reg, NEW VARIABLE buf
      PROVE  Mid(reg, buf)!Spec => \EE q : High(q)!Spec
  <2>1. ASSUME NEW VARIABLE q
        PROVE  Mid(reg, buf)!Spec /\ [](q = qbar(reg, buf)) => High(q)!Spec
    BY TwoStageRefinement, PTL
  <2> QED BY <2>1, EEIntro
<1>2. (\EE reg, buf : Mid(reg, buf)!Spec) => \EE q : High(q)!Spec
  BY <1>1, EEElim
<1> QED BY <1>2, PTL DEF TwoStage, FIFO
=============================================================================
