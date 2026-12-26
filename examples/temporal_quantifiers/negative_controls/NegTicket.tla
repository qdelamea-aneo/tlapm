------------------------------- MODULE NegTicket -------------------------------
(* Negative controls for TicketRefine: every theorem of this module is FALSE.  *)
(*   NoCorrection  the prediction is used as it is, without the test p > last: *)
(*                 a prediction that is never used may be a used ticket.       *)
(*   NoHistory     used is rebuilt from last, as 0..last.                      *)
(*   NoProphecy    next is guessed from the past, as last + 1.                 *)
(*   Unpredictable the prediction ranges over 0..9 although the ticket can be  *)
(*                 any number: Possible does not hold.                         *)
EXTENDS TicketRefine

THEOREM NoCorrection ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE p, NEW VARIABLE n,
         h \subseteq Nat, last \in Nat \cup {-1}, \A i \in h : i =< last,
         p \in Nat, p' \in Nat, Low(last)!Take, h' = h, p' = p,
         n = (IF x # -1 THEN -1 ELSE p), (n = (IF x # -1 THEN -1 ELSE p))'
  PROVE  High(h, n)!Next
BY DEF Low!Take, High!Next, High!Print, High!Take, Low!Empty, High!Empty

THEOREM NoHistory ==
  ASSUME NEW VARIABLE last, NEW VARIABLE a, NEW VARIABLE p, NEW VARIABLE n,
         last \in Nat \cup {-1}, p \in Nat, p' \in Nat, Low(last)!Print, x' = p,
         a = 0..last, (a = 0..last)',
         n = nextBar(last, p), (n = nextBar(last, p))'
  PROVE  High(a, n)!Next
BY DEF Low!Print, High!Next, High!Print, High!Take, Low!Empty, High!Empty, nextBar

THEOREM NoProphecy ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE n,
         h \subseteq Nat, last \in Nat \cup {-1}, \A i \in h : i =< last,
         Low(last)!Print, h' = h \cup {x'},
         n = (IF x # -1 THEN -1 ELSE last + 1), (n = (IF x # -1 THEN -1 ELSE last + 1))'
  PROVE  High(h, n)!Next
BY DEF Low!Print, High!Next, High!Print, High!Take, Low!Empty, High!Empty

Q == INSTANCE AuxProphecy WITH
       Values <- 0..9,
       Uses   <- LAMBDA u, w : u = -1 /\ w # -1,
       Good   <- LAMBDA i, u, w : w = i
THEOREM Unpredictable ==
  ASSUME NEW VARIABLE last PROVE Low(last)!Spec => \EE p : Q!Prophecy(x, p)
<1>1. Q!Possible(x) => \EE p : Q!Prophecy(x, p)  BY Q!ProphecyExists, AAElim
<1>2. [Low(last)!Next]_<<x, last>> => [Q!PossibleNext(x)]_x
  BY DEF Q!PossibleNext, Low!Next, Low!Print, Low!Take, Low!Empty
<1>3. Q!PossibleInit  BY DEF Q!PossibleInit
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Low!Spec, Q!Possible
================================================================================
