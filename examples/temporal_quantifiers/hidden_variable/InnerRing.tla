----------------------------- MODULE InnerRing -----------------------------
(* The queue of InnerTwoStage implemented by a circular array arr with N    *)
(* slots: cnt messages, the oldest one in arr[hd].                          *)
EXTENDS Naturals, Sequences
CONSTANTS Message, N
VARIABLES in, out, reg, arr, hd, cnt
InChan  == INSTANCE Channel WITH Data <- Message, chan <- in
OutChan == INSTANCE Channel WITH Data <- Message, chan <- out
vars == <<in, out, reg, arr, hd, cnt>>

Init == /\ InChan!Init /\ OutChan!Init /\ reg = << >>
        /\ arr \in [0..(N-1) -> Message] /\ hd = 0 /\ cnt = 0
SSend(msg) == InChan!Send(msg) /\ UNCHANGED <<out, reg, arr, hd, cnt>>
BufRcv   == /\ InChan!Rcv /\ reg = << >> /\ reg' = <<in.val>>
            /\ UNCHANGED <<out, arr, hd, cnt>>
Transfer == /\ reg # << >> /\ cnt < N
            /\ arr' = [arr EXCEPT ![(hd + cnt) % N] = reg[1]]
            /\ cnt' = cnt + 1 /\ reg' = << >>
            /\ UNCHANGED <<in, out, hd>>
BufSend  == /\ cnt > 0 /\ OutChan!Send(arr[hd])
            /\ hd' = (hd + 1) % N /\ cnt' = cnt - 1
            /\ UNCHANGED <<in, reg, arr>>
RRcv     == OutChan!Rcv /\ UNCHANGED <<in, reg, arr, hd, cnt>>
Next == \/ \E msg \in Message : SSend(msg)
        \/ BufRcv \/ Transfer \/ BufSend \/ RRcv

EnRcv   == ENABLED <<BufRcv>>_vars
EnTrans == ENABLED <<Transfer>>_vars
EnSend  == ENABLED <<BufSend>>_vars

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(BufRcv) /\ WF_vars(Transfer) /\ WF_vars(BufSend)
=============================================================================
