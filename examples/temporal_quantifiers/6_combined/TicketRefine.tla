------------------------------ MODULE TicketRefine ------------------------------
(* EXAMPLE 2a.  A history variable and a prophecy variable in one proof.       *)
(*                                                                             *)
(*     (\EE last : Low(last)!Spec)  =>  \EE used, next : High(used, next)!Spec *)
(*                                                                             *)
(* No function of the state (x, last) can play the parts of used and next:     *)
(*  1. used depends on the past.  The tickets 1, 5 and the tickets 4, 5 lead   *)
(*     TicketLow to the same state.  A HISTORY variable h records the tickets. *)
(*  2. next depends on the future.  When the display is free TicketLow has not *)
(*     drawn the next ticket.  A PROPHECY variable p predicts it: whenever a   *)
(*     ticket is printed, it is the value that p had before.                   *)
(* nomap_ticket.py finds no refinement mapping with only one of the two.       *)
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
       F <- LAMBDA u : {},
       G <- LAMBDA u, w, h : IF w # -1 THEN h \cup {w} ELSE h
P == INSTANCE AuxPredict WITH
       Pi <- Nat,
       C  <- LAMBDA u, w : u = -1 /\ w # -1,             \* a ticket is printed
       P  <- LAMBDA i, u, w : w = i                      \* and it is i

nextBar(last, p) == IF x # -1 THEN -1 ELSE IF p > last THEN p ELSE last + 1
--------------------------------------------------------------------------------
LEMMA HistoryExists == \EE h : H!Hist(x, h)
BY H!History, AAElim

LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE last PROVE Low(last)!Spec => \EE p : P!Predict(x, p)
<1>1. P!Possible(x) => \EE p : P!Predict(x, p)  BY P!Prediction, AAElim
<1>2. [Low(last)!Next]_<<x, last>> => [x = -1 /\ x' # -1 => \E i \in Nat : x' = i]_x
  BY DEF Low!Next, Low!Print, Low!Take, Low!Empty
<1>3. Nat # {}  OBVIOUS
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, P!Possible

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE p,
         NEW VARIABLE a, NEW VARIABLE n
  PROVE  /\ Low(last)!Spec /\ H!Hist(x, h) /\ P!Predict(x, p)
         /\ [](a = h) /\ [](n = nextBar(last, p))
         => High(a, n)!Spec
<1>. DEFINE Inv == /\ x \in Nat \cup {-1} /\ last \in Nat \cup {-1}
                   /\ h \subseteq Nat /\ \A i \in h : i =< last
<1>1. Low(last)!Init /\ h = {} => Inv
  BY DEF Low!Init, Low!Empty
<1>2. /\ Inv /\ [Low(last)!Next]_<<x, last>>
      /\ [x' # x /\ h' = IF x' # -1 THEN h \cup {x'} ELSE h]_<<h, x>>
      => Inv'
  BY DEF Low!Next, Low!Print, Low!Take, Low!Empty
<1>3. Low(last)!Init /\ h = {} /\ p \in Nat /\ a = h /\ n = nextBar(last, p)
        => High(a, n)!Init
  BY DEF Low!Init, High!Init, nextBar, Low!Empty, High!Empty
<1>4. /\ Inv /\ [Low(last)!Next]_<<x, last>>
      /\ [x' # x /\ h' = IF x' # -1 THEN h \cup {x'} ELSE h]_<<h, x>>
      /\ [/\ x' # x
          /\ IF x = -1 /\ x' # -1 THEN x' = p /\ p' \in Nat ELSE p' = p]_<<p, x>>
      /\ p \in Nat /\ a = h /\ n = nextBar(last, p) /\ (a = h)' /\ (n = nextBar(last, p))'
      => [High(a, n)!Next]_<<x, a, n>>
  BY DEF Low!Next, Low!Print, Low!Take, High!Next, High!Print, High!Take,
         nextBar, Low!Empty, High!Empty
<1>5. /\ p \in Nat
      /\ [/\ x' # x
          /\ IF x = -1 /\ x' # -1 THEN x' = p /\ p' \in Nat ELSE p' = p]_<<p, x>>
      => (p \in Nat)'
  OBVIOUS
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL
         DEF Low!Spec, High!Spec, H!Hist, P!Predict
--------------------------------------------------------------------------------
THEOREM Implements ==
  (\EE last : Low(last)!Spec) => \EE used, next : High(used, next)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE used, next : High(used, next)!Spec
  BY EEElim
<1>2. SUFFICES ASSUME NEW VARIABLE h, H!Hist(x, h)
               PROVE  \EE used, next : High(used, next)!Spec
  BY HistoryExists, EEElim
<1>3. \EE p : P!Predict(x, p)  BY <1>1, ProphecyExists, PTL
<1>4. SUFFICES ASSUME NEW VARIABLE p, P!Predict(x, p)
               PROVE  \EE used, next : High(used, next)!Spec
  BY <1>3, EEElim
<1>5. ASSUME NEW VARIABLE a, NEW VARIABLE n
      PROVE  [](a = h) /\ [](n = nextBar(last, p)) => High(a, n)!Spec
  BY <1>1, <1>2, <1>4, Refinement, PTL
<1>. QED BY <1>5, EEIntro
================================================================================
