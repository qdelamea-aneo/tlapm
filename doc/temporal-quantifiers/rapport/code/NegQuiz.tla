-------------------------------- MODULE NegQuiz --------------------------------
(* Negative controls for QuizRefine: every theorem of this module is FALSE.    *)
(* Each one is the refinement of one step, without one of the variables.       *)
(*   NoHistory     shown is computed from last, as 1..last.                    *)
(*   NoProphecy    secret is computed from last, as last + 1.                  *)
(*   NoStuttering  secret is p as soon as the board is blank: Clear and Choose *)
(*                 would be one step.                                          *)
EXTENDS QuizRefine

Types(last, h, p) == /\ x \in Nat /\ last \in Nat /\ p \in Nat \ {0}
                     /\ h \subseteq Nat /\ \A i \in h : i =< last

THEOREM NoHistory ==
  ASSUME NEW VARIABLE last, NEW VARIABLE p, NEW VARIABLE s,
         x \in Nat, last \in Nat, p \in Nat \ {0}, s = 0,
         Low(last)!Show, P!ProphecyNext(x, p), S!AfterNext(x, s)
  PROVE  High(1..last, secretBar(p, s))!Next
BY DEF Low!Show, P!ProphecyNext, S!AfterNext, secretBar,
       High!Next, High!Choose, High!Show, High!Clear

THEOREM NoProphecy ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE s,
         Types(last, h, 1), s = 0,
         Low(last)!Show, H!HistoryNext(x, h), S!AfterNext(x, s)
  PROVE  High(h, secretBar(last + 1, s))!Next
BY DEF Types, Low!Show, H!HistoryNext, S!AfterNext, secretBar,
       High!Next, High!Choose, High!Show, High!Clear

THEOREM NoStuttering ==
  ASSUME NEW VARIABLE last, NEW VARIABLE h, NEW VARIABLE p,
         Types(last, h, p),
         Low(last)!Clear, H!HistoryNext(x, h), P!ProphecyNext(x, p)
  PROVE  High(h, secretBar(p, 0))!Next
BY DEF Types, Low!Clear, H!HistoryNext, P!ProphecyNext, secretBar,
       High!Next, High!Choose, High!Show, High!Clear
================================================================================
