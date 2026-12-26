------------------------------ MODULE QueueLog ------------------------------
(***************************************************************************)
(* (\EE q : Queue) => (\EE log, pos : Log).  No refinement mapping exists: *)
(* after Send and Deliver of the same value d, twice in a row, the state   *)
(* <<in, out, q>> is <<d, d, <<>>>> in both cases, but the log has grown.  *)
(* The history variable h records the values sent; the mapping is          *)
(*      log <- h,   pos <- Len(h) - Len(q).                                *)
(***************************************************************************)
EXTENDS Naturals, Sequences, TLAPS
CONSTANTS Data, none
ASSUME NoneNotData == none \notin Data
VARIABLES in, out
Q(q)       == INSTANCE Queue
L(log,pos) == INSTANCE Log

(* The history variable, and the specification that contains it.            *)
H == INSTANCE AuxHistory WITH                \* u is Q(q)!vars = <<in, out, q>>
        Init   <- LAMBDA u : <<>>,
        Update <- LAMBDA u, w, h : IF w[3] = Append(u[3], w[1])
                                     THEN Append(h, w[1]) ELSE h
Rec(q,h)   == H!History(Q(q)!vars, h)
NextH(q,h) == \/ Q(q)!Send /\ h' = Append(h, in')
              \/ Q(q)!Deliver /\ h' = h
SpecH(q,h) == /\ Q(q)!Init /\ h = <<>>
              /\ [][NextH(q,h)]_<<Q(q)!vars, h>>
              /\ Q(q)!Fair

TypeOK(q,h) == q \in Seq(Data) /\ h \in Seq(Data) /\ Len(q) =< Len(h)
Inv(q,h)    == /\ TypeOK(q,h)
               /\ \A i \in 1..Len(q) : q[i] = h[Len(h) - Len(q) + i]
posbar(q,h) == Len(h) - Len(q)
-----------------------------------------------------------------------------
LEMMA InvH == ASSUME NEW VARIABLE q, NEW VARIABLE h PROVE SpecH(q,h) => []Inv(q,h)
<1>1. Q(q)!Init /\ h = <<>> => Inv(q,h)  BY DEF Q!Init, Inv, TypeOK
<1>2. Inv(q,h) /\ [NextH(q,h)]_<<Q(q)!vars, h>> => Inv(q,h)'
  <2>. SUFFICES ASSUME Inv(q,h), [NextH(q,h)]_<<Q(q)!vars, h>> PROVE Inv(q,h)'  OBVIOUS
  <2>. USE DEF Inv, TypeOK
  <2>1. CASE UNCHANGED <<Q(q)!vars, h>>  BY <2>1 DEF Q!vars
  <2>2. CASE Q(q)!Send /\ h' = Append(h, in')  BY <2>2 DEF Q!Send
  <2>3. CASE Q(q)!Deliver /\ h' = h
    <3>1. q' \in Seq(Data) /\ Len(q') = Len(q) - 1 /\ Len(q) > 0  BY <2>3 DEF Q!Deliver
    <3>2. \A i \in 1..Len(q') : q'[i] = q[i+1]  BY <2>3 DEF Q!Deliver
    <3>. QED BY <3>1, <3>2, <2>3
  <2>. QED BY <2>1, <2>2, <2>3 DEF NextH
<1>. QED BY <1>1, <1>2, PTL DEF SpecH

(* The refinement: an ordinary proof about the declared variables.         *)
LEMMA Ref == ASSUME NEW VARIABLE q, NEW VARIABLE h, NEW VARIABLE log, NEW VARIABLE pos
             PROVE  SpecH(q,h) /\ [](log = h) /\ [](pos = posbar(q,h)) => L(log,pos)!Spec
<1>. DEFINE B == log = h /\ pos = posbar(q,h)
<1>1. Q(q)!Init /\ h = <<>> /\ B => L(log,pos)!Init  BY DEF Q!Init, L!Init, posbar
<1>2. Inv(q,h) /\ B /\ B' /\ Q(q)!Send /\ h' = Append(h, in') => L(log,pos)!Send
  BY DEF Inv, TypeOK, Q!Send, L!Send, posbar
<1>3. Inv(q,h) /\ B /\ B' /\ Q(q)!Deliver /\ h' = h => L(log,pos)!Deliver /\ pos' # pos
  BY DEF Inv, TypeOK, Q!Deliver, L!Deliver, posbar
<1>4. B /\ B' /\ UNCHANGED <<Q(q)!vars, h>> => UNCHANGED L(log,pos)!vars
  BY DEF Q!vars, L!vars, posbar
<1>5. Inv(q,h) /\ B /\ L(log,pos)!En => Q(q)!En
  <2>1. L(log,pos)!En => pos < Len(log)  BY ExpandENABLED DEF L!En, L!Deliver, L!vars
  <2>2. Inv(q,h) /\ B /\ pos < Len(log) => q \in Seq(Data) /\ q # <<>>  BY DEF Inv, TypeOK, posbar
  <2>3. q \in Seq(Data) /\ q # <<>> => Tail(q) # q  OBVIOUS
  <2>4. q # <<>> /\ Tail(q) # q => Q(q)!En  BY ExpandENABLED DEF Q!En, Q!Deliver, Q!vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>6. Inv(q,h) /\ Q(q)!Deliver => ~Q(q)!Send  BY DEF Inv, TypeOK, Q!Deliver, Q!Send
<1>7. Inv(q,h) /\ B /\ B' /\ [NextH(q,h)]_<<Q(q)!vars, h>> => [L(log,pos)!Next]_(L(log,pos)!vars)
  <2>. HIDE DEF B
  <2>. QED BY <1>2, <1>3, <1>4 DEF NextH, L!Next
<1>8. Inv(q,h) /\ B /\ B' /\ [NextH(q,h)]_<<Q(q)!vars, h>> /\ <<Q(q)!Deliver>>_(Q(q)!vars)
      => <<L(log,pos)!Deliver>>_(L(log,pos)!vars)
  <2>. HIDE DEF B
  <2>1. pos' # pos => L(log,pos)!vars' # L(log,pos)!vars  BY DEF L!vars
  <2>. QED BY <1>3, <1>6, <2>1 DEF NextH
<1>. QED BY <1>1, <1>5, <1>7, <1>8, InvH, PTL
        DEF SpecH, L!Spec, L!Fair, L!En, Q!Fair, Q!En
-----------------------------------------------------------------------------
THEOREM AddHistory == ASSUME NEW VARIABLE q PROVE Q(q)!Spec => \EE h : SpecH(q,h)
<1>1. \EE h : Rec(q,h)  BY H!HistoryExists, AAElim DEF Rec
<1>2. ASSUME NEW VARIABLE g PROVE Q(q)!Spec /\ Rec(q,g) => SpecH(q,g)
  <2>1. Q(q)!Init => q \in Seq(Data)  BY DEF Q!Init
  <2>2. q \in Seq(Data) /\ [Q(q)!Next]_(Q(q)!vars) => (q \in Seq(Data))'
    BY DEF Q!Next, Q!Send, Q!Deliver, Q!vars
  <2>3. /\ q \in Seq(Data)
        /\ [Q(q)!Next]_(Q(q)!vars)
        /\ [H!HistoryNext(Q(q)!vars, g)]_<<g, Q(q)!vars>>
        => [NextH(q,g)]_<<Q(q)!vars, g>>
    BY DEF Q!Next, NextH, Q!Send, Q!Deliver, Q!vars, H!HistoryNext
  <2>. QED BY <2>1, <2>2, <2>3, PTL DEF Q!Spec, Rec, H!History, H!HistoryInit, SpecH
<1>3. ASSUME NEW VARIABLE g, Q(q)!Spec, Rec(q,g) PROVE \EE h : SpecH(q,h)
  <2>1. SpecH(q,g)  BY <1>3, <1>2, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, <1>3, EEElim

THEOREM DropHistory == ASSUME NEW VARIABLE q PROVE (\EE h : SpecH(q,h)) => Q(q)!Spec
<1>1. ASSUME NEW VARIABLE h PROVE SpecH(q,h) => Q(q)!Spec
  <2>1. [NextH(q,h)]_<<Q(q)!vars, h>> => [Q(q)!Next]_(Q(q)!vars)  BY DEF NextH, Q!Next
  <2>. QED BY <2>1, PTL DEF SpecH, Q!Spec
<1>. QED BY <1>1, EEElim

THEOREM Refines == (\EE q : Q(q)!Spec) => \EE log, pos : L(log,pos)!Spec
<1>1. ASSUME NEW VARIABLE q PROVE Q(q)!Spec => \EE log, pos : L(log,pos)!Spec
  <2>1. ASSUME NEW VARIABLE h PROVE SpecH(q,h) => \EE log, pos : L(log,pos)!Spec
    <3>1. ASSUME NEW VARIABLE log, NEW VARIABLE pos
          PROVE  SpecH(q,h) /\ [](log = h) /\ [](pos = posbar(q,h)) => L(log,pos)!Spec
      BY Ref, PTL
    <3>. QED BY <3>1, EEIntro
  <2>2. Q(q)!Spec => \EE h : SpecH(q,h)  BY AddHistory, PTL
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, EEElim
=============================================================================
