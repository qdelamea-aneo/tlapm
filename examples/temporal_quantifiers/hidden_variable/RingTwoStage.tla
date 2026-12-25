---------------------------- MODULE RingTwoStage ----------------------------
(* Ring => TwoStage: a circular array implements the queue.  Two hidden     *)
(* variables on the abstract side; the witness for reg is reg itself.       *)
EXTENDS HiddenSpecs

Slot(hd, i) == (hd + i) % N        (* the i-th message is in arr[Slot(hd,i)] *)
bufbar(arr, hd, cnt) == [i \in 1..cnt |-> arr[Slot(hd, i - 1)]]

RingTypeOK(reg, arr, hd, cnt) ==
  /\ in \in Chan /\ out \in Chan
  /\ reg \in {<< >>} \cup {<<m>> : m \in Message}
  /\ arr \in [0..(N-1) -> Message]
  /\ hd \in 0..(N-1) /\ cnt \in 0..N

USE DEF Low!InChan!TypeInvariant, Low!InChan!Init, Low!InChan!Send,
        Low!InChan!Rcv, Low!OutChan!TypeInvariant, Low!OutChan!Init,
        Low!OutChan!Send, Low!OutChan!Rcv
USE DEF Mid!InChan!TypeInvariant, Mid!InChan!Init, Mid!InChan!Send,
        Mid!InChan!Rcv, Mid!OutChan!TypeInvariant, Mid!OutChan!Init,
        Mid!OutChan!Send, Mid!OutChan!Rcv

(* arithmetic modulo N, reduced to case distinctions *)
LEMMA SlotVal ==
  ASSUME NEW hd \in 0..(N-1), NEW i \in 0..N
  PROVE  Slot(hd, i) = IF hd + i < N THEN hd + i ELSE hd + i - N
BY NPos, Z3 DEF Slot

(* what the two array operations do to the represented queue *)
LEMMA PutQueue ==
  ASSUME NEW arr \in [0..(N-1) -> Message], NEW hd \in 0..(N-1),
         NEW cnt \in 0..(N-1), NEW m \in Message
  PROVE  bufbar([arr EXCEPT ![Slot(hd, cnt)] = m], hd, cnt + 1)
           = Append(bufbar(arr, hd, cnt), m)
<1> DEFINE arr2 == [arr EXCEPT ![Slot(hd, cnt)] = m]
<1>1. \A i \in 0..cnt : /\ Slot(hd, i) \in 0..(N-1)
                        /\ i # cnt => Slot(hd, i) # Slot(hd, cnt)
  BY NPos, SlotVal
<1>2. \A i \in 1..(cnt+1) :
         arr2[Slot(hd, i-1)] = IF i = cnt + 1 THEN m ELSE arr[Slot(hd, i-1)]
  <2> TAKE i \in 1..(cnt+1)
  <2>1. i - 1 \in 0..cnt /\ (i - 1 = cnt <=> i = cnt + 1)  BY NPos
  <2> QED BY <1>1, <2>1, NPos
<1> HIDE DEF arr2
<1>3. bufbar(arr, hd, cnt) \in Seq(Message) /\ Len(bufbar(arr, hd, cnt)) = cnt
  BY <1>1, NPos DEF bufbar
<1> QED BY <1>2, <1>3, NPos DEF bufbar, arr2

LEMMA GetQueue ==
  ASSUME NEW arr \in [0..(N-1) -> Message], NEW hd \in 0..(N-1), NEW cnt \in 1..N
  PROVE  /\ bufbar(arr, hd, cnt) # << >>
         /\ Head(bufbar(arr, hd, cnt)) = arr[hd]
         /\ Tail(bufbar(arr, hd, cnt)) = bufbar(arr, Slot(hd, 1), cnt - 1)
<1>1. \A i \in 0..(cnt-1) : Slot(hd, i) \in 0..(N-1)  BY NPos, SlotVal
<1>2. Slot(hd, 0) = hd /\ Slot(hd, 1) \in 0..(N-1)    BY NPos, SlotVal
<1>3. \A i \in 0..(cnt-2) : Slot(Slot(hd, 1), i) = Slot(hd, i + 1)
  <2> TAKE i \in 0..(cnt-2)
  <2>1. i \in 0..N /\ i + 1 \in 0..N /\ 1 \in 0..N  BY NPos
  <2>2. Slot(hd, 1) = IF hd + 1 < N THEN hd + 1 ELSE hd + 1 - N
    BY <2>1, SlotVal
  <2>3. Slot(hd, i+1) = IF hd + (i+1) < N THEN hd + (i+1) ELSE hd + (i+1) - N
    BY <2>1, SlotVal
  <2>4. Slot(Slot(hd, 1), i)
          = IF Slot(hd, 1) + i < N THEN Slot(hd, 1) + i ELSE Slot(hd, 1) + i - N
    BY <2>1, <1>2, SlotVal
  <2> QED BY <2>1, <2>2, <2>3, <2>4, NPos
<1>4. bufbar(arr, hd, cnt) \in Seq(Message) /\ Len(bufbar(arr, hd, cnt)) = cnt
  BY <1>1, NPos DEF bufbar
<1>5. \A i \in 1..(cnt-1) :
        bufbar(arr, hd, cnt)[i+1] = bufbar(arr, Slot(hd, 1), cnt - 1)[i]
  BY <1>3, NPos DEF bufbar
<1>6. bufbar(arr, hd, cnt)[1] = arr[hd]  BY <1>2, NPos DEF bufbar
<1>7. bufbar(arr, Slot(hd, 1), cnt - 1) \in Seq(Message)
      /\ Len(bufbar(arr, Slot(hd, 1), cnt - 1)) = cnt - 1
  <2>1. \A i \in 1..(cnt-1) : Slot(Slot(hd, 1), i - 1) \in 0..(N-1)
    BY <1>1, <1>3, NPos
  <2> QED BY <2>1, NPos DEF bufbar
<1> QED BY <1>4, <1>5, <1>6, <1>7, NPos

LEMMA QueueType ==
  ASSUME NEW arr \in [0..(N-1) -> Message], NEW hd \in 0..(N-1), NEW cnt \in 0..N
  PROVE  /\ Len(bufbar(arr, hd, cnt)) = cnt
         /\ bufbar(arr, hd, cnt) = << >> <=> cnt = 0
BY NPos DEF bufbar

LEMMA RingTyping ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE arr, NEW VARIABLE hd, NEW VARIABLE cnt
  PROVE  Low(reg, arr, hd, cnt)!Spec => []RingTypeOK(reg, arr, hd, cnt)
<1>1. Low(reg, arr, hd, cnt)!Init => RingTypeOK(reg, arr, hd, cnt)
  BY NPos DEF Low!Init, RingTypeOK, Chan
<1>2. RingTypeOK(reg, arr, hd, cnt) /\ [Low(reg, arr, hd, cnt)!Next]_(Low(reg, arr, hd, cnt)!vars)
        => RingTypeOK(reg, arr, hd, cnt)'
  <2> SUFFICES ASSUME RingTypeOK(reg, arr, hd, cnt),
                      [Low(reg, arr, hd, cnt)!Next]_(Low(reg, arr, hd, cnt)!vars)
               PROVE  RingTypeOK(reg, arr, hd, cnt)'
    OBVIOUS
  <2> USE NPos DEF RingTypeOK, Chan
  <2>0. (hd + 1) % N \in 0..(N-1)  BY SlotVal DEF Slot
  <2>1. ASSUME NEW msg \in Message, Low(reg, arr, hd, cnt)!SSend(msg)
        PROVE RingTypeOK(reg, arr, hd, cnt)'
    BY <2>1 DEF Low!SSend
  <2>2. CASE Low(reg, arr, hd, cnt)!BufRcv    BY <2>2 DEF Low!BufRcv
  <2>3. CASE Low(reg, arr, hd, cnt)!Transfer  BY <2>3 DEF Low!Transfer
  <2>4. CASE Low(reg, arr, hd, cnt)!BufSend   BY <2>0, <2>4 DEF Low!BufSend
  <2>5. CASE Low(reg, arr, hd, cnt)!RRcv      BY <2>5 DEF Low!RRcv
  <2>6. CASE UNCHANGED Low(reg, arr, hd, cnt)!vars  BY <2>6 DEF Low!vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Low!Next
<1> QED BY <1>1, <1>2, PTL DEF Low!Spec

LEMMA RingRefinement ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE arr, NEW VARIABLE hd, NEW VARIABLE cnt,
         NEW VARIABLE r, NEW VARIABLE b
  PROVE  /\ Low(reg, arr, hd, cnt)!Spec
         /\ [](r = reg) /\ [](b = bufbar(arr, hd, cnt))
         => Mid(r, b)!Spec
<1> DEFINE L == <<reg, arr, hd, cnt>>
           Map == r = reg /\ b = bufbar(arr, hd, cnt)
           Ctx == RingTypeOK(reg, arr, hd, cnt) /\ Map /\ Map'
<1>1. Low(reg, arr, hd, cnt)!Init /\ Map => Mid(r, b)!Init
  BY NPos DEF Low!Init, Mid!Init, bufbar
<1>2. Ctx /\ Low(reg, arr, hd, cnt)!BufRcv => <<Mid(r, b)!BufRcv>>_(Mid(r, b)!vars)
  BY DEF Low!BufRcv, Mid!BufRcv, Mid!vars
<1>3. Ctx /\ Low(reg, arr, hd, cnt)!Transfer => <<Mid(r, b)!Transfer>>_(Mid(r, b)!vars)
  <2> SUFFICES ASSUME Ctx, Low(reg, arr, hd, cnt)!Transfer
               PROVE  <<Mid(r, b)!Transfer>>_(Mid(r, b)!vars)
    OBVIOUS
  <2>1. cnt \in 0..(N-1) /\ reg[1] \in Message  BY NPos DEF Low!Transfer, RingTypeOK
  <2>2. b' = Append(b, reg[1])
    BY <2>1, PutQueue DEF Low!Transfer, RingTypeOK, Slot
  <2>3. Len(b) = cnt  BY QueueType DEF RingTypeOK
  <2> QED BY <2>1, <2>2, <2>3 DEF Low!Transfer, Mid!Transfer, Mid!vars
<1>4. Ctx /\ Low(reg, arr, hd, cnt)!BufSend => <<Mid(r, b)!BufSend>>_(Mid(r, b)!vars)
  <2> SUFFICES ASSUME Ctx, Low(reg, arr, hd, cnt)!BufSend
               PROVE  <<Mid(r, b)!BufSend>>_(Mid(r, b)!vars)
    OBVIOUS
  <2>1. cnt \in 1..N  BY NPos DEF Low!BufSend, RingTypeOK
  <2>2. b # << >> /\ Head(b) = arr[hd] /\ b' = Tail(b)
    BY <2>1, GetQueue DEF Low!BufSend, RingTypeOK, Slot
  <2>3. out' # out  BY DEF Low!BufSend, RingTypeOK, Chan
  <2> QED BY <2>2, <2>3 DEF Low!BufSend, Mid!BufSend, Mid!vars
<1>5. Ctx /\ [Low(reg, arr, hd, cnt)!Next]_(Low(reg, arr, hd, cnt)!vars)
        => [Mid(r, b)!Next]_(Mid(r, b)!vars)
  <2>1. ASSUME Ctx, NEW msg \in Message, Low(reg, arr, hd, cnt)!SSend(msg)
        PROVE  Mid(r, b)!SSend(msg)
    BY <2>1 DEF Low!SSend, Mid!SSend
  <2>2. Ctx /\ Low(reg, arr, hd, cnt)!RRcv => Mid(r, b)!RRcv
    BY DEF Low!RRcv, Mid!RRcv
  <2>3. Ctx /\ UNCHANGED Low(reg, arr, hd, cnt)!vars => UNCHANGED Mid(r, b)!vars
    BY DEF Low!vars, Mid!vars
  <2> QED BY <2>1, <2>2, <2>3, <1>2, <1>3, <1>4 DEF Low!Next, Mid!Next
(* the abstract actions are enabled only if the concrete ones are *)
<1> DEFINE T == RingTypeOK(reg, arr, hd, cnt) /\ Map
<1>6. T /\ Mid(r, b)!EnRcv => Low(reg, arr, hd, cnt)!EnRcv
  <2>1. Mid(r, b)!EnRcv => in.rdy # in.ack /\ r = << >>
    BY ExpandENABLED DEF Mid!EnRcv, Mid!BufRcv, Mid!vars
  <2>2. in.rdy # in.ack /\ reg = << >> => Low(reg, arr, hd, cnt)!EnRcv
    BY ExpandENABLED DEF Low!EnRcv, Low!BufRcv, Low!vars
  <2> QED BY <2>1, <2>2
<1>7. T /\ Mid(r, b)!EnTrans => Low(reg, arr, hd, cnt)!EnTrans
  <2>1. Mid(r, b)!EnTrans => r # << >> /\ Len(b) < N
    BY ExpandENABLED DEF Mid!EnTrans, Mid!Transfer, Mid!vars
  <2>2. reg # << >> /\ cnt < N => Low(reg, arr, hd, cnt)!EnTrans
    BY ExpandENABLED DEF Low!EnTrans, Low!Transfer, Low!vars
  <2>3. T => Len(b) = cnt  BY QueueType DEF RingTypeOK
  <2> QED BY <2>1, <2>2, <2>3
<1>8. T /\ Mid(r, b)!EnSend => Low(reg, arr, hd, cnt)!EnSend
  <2>1. Mid(r, b)!EnSend => out.rdy = out.ack /\ b # << >>
    BY ExpandENABLED DEF Mid!EnSend, Mid!BufSend, Mid!vars
  <2>2. RingTypeOK(reg, arr, hd, cnt) => cnt \in Nat /\ cnt - 1 # cnt  BY NPos DEF RingTypeOK
  <2>3. RingTypeOK(reg, arr, hd, cnt) /\ out.rdy = out.ack /\ cnt > 0
          => Low(reg, arr, hd, cnt)!EnSend
    BY <2>2, ExpandENABLED DEF Low!EnSend, Low!BufSend, Low!vars
  <2>4. T /\ b # << >> => cnt > 0  BY QueueType, NPos DEF RingTypeOK
  <2> QED BY <2>1, <2>3, <2>4
<1>9. Low(reg, arr, hd, cnt)!Spec => []RingTypeOK(reg, arr, hd, cnt)  BY RingTyping, PTL
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, PTL
  DEF Low!Spec, Mid!Spec, Low!EnRcv, Low!EnTrans, Low!EnSend,
      Mid!EnRcv, Mid!EnTrans, Mid!EnSend

THEOREM RingImplementsTwoStage == Ring => TwoStage
<1>1. ASSUME NEW VARIABLE reg, NEW VARIABLE arr, NEW VARIABLE hd, NEW VARIABLE cnt
      PROVE  Low(reg, arr, hd, cnt)!Spec => TwoStage
  <2>1. ASSUME NEW VARIABLE r, NEW VARIABLE b
        PROVE  /\ Low(reg, arr, hd, cnt)!Spec
               /\ [](r = reg) /\ [](b = bufbar(arr, hd, cnt))
               => Mid(r, b)!Spec
    BY RingRefinement, PTL
  <2> QED BY <2>1, EEIntro
<1>2. (\EE reg, arr, hd, cnt : Low(reg, arr, hd, cnt)!Spec) => TwoStage
  BY <1>1, EEElim
<1> QED BY <1>2, PTL DEF Ring
=============================================================================
