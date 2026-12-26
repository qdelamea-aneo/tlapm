----------------------------- MODULE InnerFIFO -----------------------------
(* The bounded FIFO of "Specifying Systems", chapter 4, with its internal   *)
(* queue q visible, plus weak fairness of the two actions of the buffer.    *)
EXTENDS Naturals, Sequences
CONSTANTS Message, N
VARIABLES in, out, q
InChan  == INSTANCE Channel WITH Data <- Message, chan <- in
OutChan == INSTANCE Channel WITH Data <- Message, chan <- out
vars == <<in, out, q>>

Init == InChan!Init /\ OutChan!Init /\ q = << >>
SSend(msg) == InChan!Send(msg) /\ UNCHANGED <<out, q>>
BufRcv  == InChan!Rcv /\ Len(q) < N /\ q' = Append(q, in.val) /\ out' = out
BufSend == q # << >> /\ OutChan!Send(Head(q)) /\ q' = Tail(q) /\ in' = in
RRcv    == OutChan!Rcv /\ UNCHANGED <<in, q>>
Next == (\E msg \in Message : SSend(msg)) \/ BufRcv \/ BufSend \/ RRcv

(* names for the enabledness conditions, for the clients of the module *)
EnRcv  == ENABLED <<BufRcv>>_vars
EnSend == ENABLED <<BufSend>>_vars

Spec == Init /\ [][Next]_vars /\ WF_vars(BufRcv) /\ WF_vars(BufSend)
=============================================================================
