------------------------------ MODULE TicketRefine ------------------------------
(* A history variable and a prophecy variable in one proof.                    *)
(*                                                                             *)
(*     (\EE last : Low(last)!Spec)  =>  \EE used, next : High(used, next)!Spec *)
(*                                                                             *)
(* No function of the state (x, last) can play the parts of used and next:     *)
(*  1. used depends on the past.  The tickets 1, 5 and the tickets 4, 5 lead   *)
(*     TicketLow to the same state.  A HISTORY variable h records the tickets. *)
(*  2. next depends on the future.  When the display is free TicketLow has not *)
(*     drawn the next ticket.  A PROPHECY variable p predicts it: whenever a   *)
(*     ticket is printed, it is the value that p had before.                   *)
(* search/nomap_ticket.py finds no refinement mapping with only one of the two.*)
(*                                                                             *)
(* A prediction that is never used can be wrong.  If the dispenser stops for   *)
(* ever with a free display, nothing prevents p from being a ticket already    *)
(* used, and TicketHigh forbids that.  The mapping therefore corrects p when   *)
(* p =< last; the correction never applies to a prediction that is used.       *)
EXTENDS Integers, TLAPS
VARIABLE x

Low(last)        == INSTANCE TicketLow
High(used, next) == INSTANCE TicketHigh

H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : {},
       Update <- LAMBDA u, w, h : IF w # -1 THEN h \cup {w} ELSE h
P == INSTANCE AuxProphecy WITH
       Values <- Nat,
       Uses   <- LAMBDA u, w : u = -1 /\ w # -1,             \* a ticket is printed
       Good   <- LAMBDA i, u, w : w = i                      \* and it is i

nextBar(last, p) == IF x # -1 THEN -1 ELSE IF p > last THEN p ELSE last + 1
--------------------------------------------------------------------------------
LEMMA HistoryExists == \EE h : H!History(x, h)
BY H!HistoryExists, AAElim

LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE last PROVE Low(last)!Spec => \EE p : P!Prophecy(x, p)
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)  BY P!ProphecyExists, AAElim
<1>2. [Low(last)!Next]_<<x, last>> => [P!PossibleNext(x)]_x
  BY DEF P!PossibleNext, Low!Next, Low!Print, Low!Take, Low!Empty
<1>3. P!PossibleInit  BY DEF P!PossibleInit
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE p
  PROVE  /\ Low(last)!Spec /\ H!History(x, h) /\ P!Prophecy(x, p)
         => High(h, nextBar(last, p))!Spec
<1>. DEFINE Inv == /\ x \in Nat \cup {-1} /\ last \in Nat \cup {-1}
                   /\ h \subseteq Nat /\ \A i \in h : i =< last
<1>1. Low(last)!Init /\ H!HistoryInit(x, h) => Inv
  BY DEF H!HistoryInit, Low!Init, Low!Empty
<1>2. /\ Inv /\ [Low(last)!Next]_<<x, last>>
      /\ [H!HistoryNext(x, h)]_<<h, x>>
      => Inv'
  BY DEF H!HistoryNext, Low!Next, Low!Print, Low!Take, Low!Empty
<1>3. Low(last)!Init /\ H!HistoryInit(x, h) /\ P!ProphecyInit(p)
        => p \in Nat /\ High(h, nextBar(last, p))!Init
  BY DEF H!HistoryInit, P!ProphecyInit, Low!Init, High!Init, nextBar, Low!Empty, High!Empty
<1>4. /\ Inv /\ [Low(last)!Next]_<<x, last>>
      /\ [H!HistoryNext(x, h)]_<<h, x>>
      /\ [P!ProphecyNext(x, p)]_<<p, x>>
      /\ p \in Nat
      => [High(h, nextBar(last, p))!Next]_<<x, h, nextBar(last, p)>>
  BY DEF H!HistoryNext, P!ProphecyNext, Low!Next, Low!Print, Low!Take, High!Next, High!Print, High!Take,
         nextBar, Low!Empty, High!Empty
<1>5. p \in Nat /\ [P!ProphecyNext(x, p)]_<<p, x>> => (p \in Nat)'
  BY DEF P!ProphecyNext
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL
         DEF Low!Spec, High!Spec, H!History, P!Prophecy
--------------------------------------------------------------------------------
THEOREM Implements ==
  (\EE last : Low(last)!Spec) => \EE used, next : High(used, next)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE used, next : High(used, next)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!History(x, h)
               PROVE  \EE used, next : High(used, next)!Spec
  BY HistoryExists, EEElim
<1>3. \EE p : P!Prophecy(x, p)  BY <1>1, ProphecyExists, PTL
<1>4. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(x, p)
               PROVE  \EE used, next : High(used, next)!Spec
  BY <1>3, EEElim
<1>5. High(h, nextBar(last, p))!Spec
  BY <1>1, <1>2, <1>4, Refinement, PTL
<1>. QED BY <1>5, EEIntro
================================================================================
