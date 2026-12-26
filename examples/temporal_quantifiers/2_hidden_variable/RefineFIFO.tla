----------------------------- MODULE RefineFIFO -----------------------------
(* The two-stage buffer implements the bounded FIFO of capacity N+1 whose   *)
(* internal queue is hidden: Spec => \EE q : Inner(q)!Spec.                 *)
(* (Spec, Init, ... are those of InnerTwoStage.)                            *)
EXTENDS InnerTwoStage, TLAPS
ASSUME NPos == N \in Nat /\ N > 0

Inner(q) == INSTANCE InnerFIFO WITH N <- N + 1
FIFO     == \EE q : Inner(q)!Spec

(* the refinement mapping *)
qbar == IF reg = << >> THEN buf ELSE Append(buf, reg[1])

Chan == [val : Message, rdy : {0, 1}, ack : {0, 1}]
TypeOK == /\ in \in Chan /\ out \in Chan
          /\ reg \in {<< >>} \cup {<<m>> : m \in Message}
          /\ buf \in Seq(Message) /\ Len(buf) <= N

USE DEF InChan!TypeInvariant, InChan!Init, InChan!Send, InChan!Rcv,
        OutChan!TypeInvariant, OutChan!Init, OutChan!Send, OutChan!Rcv
USE DEF Inner!InChan!TypeInvariant, Inner!InChan!Init, Inner!InChan!Send,
        Inner!InChan!Rcv, Inner!OutChan!TypeInvariant, Inner!OutChan!Init,
        Inner!OutChan!Send, Inner!OutChan!Rcv

LEMMA Typing == Spec => []TypeOK
<1>1. Init => TypeOK  BY NPos DEF Init, TypeOK, Chan
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  <2> SUFFICES ASSUME TypeOK, [Next]_vars PROVE TypeOK'  OBVIOUS
  <2> USE NPos DEF TypeOK, Chan
  <2>1. ASSUME NEW msg \in Message, SSend(msg) PROVE TypeOK'  BY <2>1 DEF SSend
  <2>2. CASE BufRcv    BY <2>2 DEF BufRcv
  <2>3. CASE Transfer  BY <2>3 DEF Transfer
  <2>4. CASE BufSend   BY <2>4 DEF BufSend
  <2>5. CASE RRcv      BY <2>5 DEF RRcv
  <2>6. CASE UNCHANGED vars  BY <2>6 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

LEMMA Refinement ==
  ASSUME NEW VARIABLE q PROVE Spec /\ [](q = qbar) => Inner(q)!Spec
(* safety: initial condition and step simulation *)
<1>1. Init /\ q = qbar => Inner(q)!Init
  BY DEF Init, qbar, Inner!Init
<1> DEFINE Ctx == TypeOK /\ q = qbar /\ (q = qbar)'
<1>2. Ctx /\ BufRcv => <<Inner(q)!BufRcv>>_(Inner(q)!vars)
  BY NPos DEF BufRcv, TypeOK, Chan, qbar, Inner!BufRcv, Inner!vars
<1>3. Ctx /\ BufSend => <<Inner(q)!BufSend>>_(Inner(q)!vars)
  BY NPos DEF BufSend, TypeOK, Chan, qbar, Inner!BufSend, Inner!vars
<1>4. Ctx /\ Transfer => UNCHANGED Inner(q)!vars
  BY NPos DEF Transfer, TypeOK, qbar, Inner!vars
<1>5. Ctx /\ [Next]_vars => [Inner(q)!Next]_(Inner(q)!vars)
  <2>1. ASSUME Ctx, NEW msg \in Message, SSend(msg) PROVE Inner(q)!SSend(msg)
    BY <2>1 DEF SSend, qbar, Inner!SSend
  <2>2. Ctx /\ RRcv => Inner(q)!RRcv
    BY DEF RRcv, qbar, Inner!RRcv
  <2>3. Ctx /\ UNCHANGED vars => UNCHANGED Inner(q)!vars
    BY DEF vars, qbar, Inner!vars
  <2> QED BY <2>1, <2>2, <2>3, <1>2, <1>3, <1>4 DEF Next, Inner!Next
(* enabledness: what the abstract conditions mean ... *)
<1>6. Inner(q)!EnRcv => in.rdy # in.ack /\ Len(q) < N + 1
  BY ExpandENABLED DEF Inner!EnRcv, Inner!BufRcv, Inner!vars
<1>7. Inner(q)!EnSend => out.rdy = out.ack /\ q # << >>
  BY ExpandENABLED DEF Inner!EnSend, Inner!BufSend, Inner!vars
(* ... and which concrete action they enable *)
<1>8. TypeOK /\ in.rdy # in.ack /\ reg = << >> => ENABLED <<BufRcv>>_vars
  BY ExpandENABLED DEF BufRcv, vars
<1>9. TypeOK /\ ~(reg = << >>) /\ Len(buf) < N => ENABLED <<Transfer>>_vars
  BY ExpandENABLED DEF Transfer, vars
<1>10. TypeOK /\ out.rdy = out.ack /\ ~(buf = << >>) => ENABLED <<BufSend>>_vars
  <2>1. ASSUME TypeOK, ~(buf = << >>) PROVE Tail(buf) # buf  BY <2>1 DEF TypeOK
  <2> QED BY <2>1, ExpandENABLED DEF BufSend, vars
<1>11. TypeOK /\ q = qbar /\ Inner(q)!EnRcv /\ ~(reg = << >>) => Len(buf) < N
  BY <1>6, NPos DEF TypeOK, qbar
<1>12. TypeOK /\ q = qbar /\ Inner(q)!EnSend /\ buf = << >>
         => ~(reg = << >>) /\ Len(buf) < N
  BY <1>7, NPos DEF TypeOK, qbar
(* progress of the register and of the queue *)
<1>13. Transfer => (reg = << >>)'
  BY DEF Transfer
<1>14. TypeOK /\ reg = << >> /\ [Next]_vars => (reg = << >>)' \/ BufRcv
  BY DEF Next, vars, SSend, Transfer, BufSend, RRcv
<1>15. TypeOK /\ Transfer => (~(buf = << >>))'
  BY DEF Transfer, TypeOK
<1>16. TypeOK /\ ~(buf = << >>) /\ [Next]_vars => (~(buf = << >>))' \/ BufSend
  BY DEF Next, vars, SSend, BufRcv, Transfer, RRcv, TypeOK
<1>17. Spec => []TypeOK  BY Typing
(* the two fairness conditions *)
<1>18. Spec /\ [](q = qbar) =>
         ([]<>~Inner(q)!EnRcv \/ []<><<Inner(q)!BufRcv>>_(Inner(q)!vars))
  BY <1>2, <1>6, <1>8, <1>9, <1>11, <1>13, <1>14, <1>17, PTL DEF Spec
<1>19. Spec /\ [](q = qbar) =>
         ([]<>~Inner(q)!EnSend \/ []<><<Inner(q)!BufSend>>_(Inner(q)!vars))
  BY <1>3, <1>7, <1>9, <1>10, <1>12, <1>15, <1>16, <1>17, PTL DEF Spec
<1> QED
  BY <1>1, <1>5, <1>17, <1>18, <1>19, PTL
  DEF Spec, Inner!Spec, Inner!EnRcv, Inner!EnSend

THEOREM Implements == Spec => FIFO
<1>1. Spec => \EE q : Inner(q)!Spec  BY Refinement, EEIntro
<1> QED BY <1>1, PTL DEF FIFO
=============================================================================
