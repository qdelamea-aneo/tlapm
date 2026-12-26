--------------------------- MODULE InnerTwoStage ---------------------------
(* A buffer with an input register reg in front of a queue buf of capacity  *)
(* N.  reg is << >> (empty) or <<m>>.  Transfer is an internal step.        *)
EXTENDS Naturals, Sequences
CONSTANTS Message, N
VARIABLES in, out, reg, buf
InChan  == INSTANCE Channel WITH Data <- Message, chan <- in
OutChan == INSTANCE Channel WITH Data <- Message, chan <- out
vars == <<in, out, reg, buf>>

Init == InChan!Init /\ OutChan!Init /\ reg = << >> /\ buf = << >>
SSend(msg) == InChan!Send(msg) /\ UNCHANGED <<out, reg, buf>>
BufRcv   == InChan!Rcv /\ reg = << >> /\ reg' = <<in.val>> /\ UNCHANGED <<out, buf>>
Transfer == /\ reg # << >> /\ Len(buf) < N
            /\ buf' = Append(buf, reg[1]) /\ reg' = << >>
            /\ UNCHANGED <<in, out>>
BufSend  == /\ buf # << >> /\ OutChan!Send(Head(buf))
            /\ buf' = Tail(buf) /\ UNCHANGED <<in, reg>>
RRcv     == OutChan!Rcv /\ UNCHANGED <<in, reg, buf>>
Next == \/ \E msg \in Message : SSend(msg)
        \/ BufRcv \/ Transfer \/ BufSend \/ RRcv

EnRcv   == ENABLED <<BufRcv>>_vars
EnTrans == ENABLED <<Transfer>>_vars
EnSend  == ENABLED <<BufSend>>_vars

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(BufRcv) /\ WF_vars(Transfer) /\ WF_vars(BufSend)
=============================================================================
