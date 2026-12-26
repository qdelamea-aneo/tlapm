---- MODULE HistoryVariable_test ----
(* Adding a history variable to a small specification, and removing it:
     Spec => \EE h : SpecH(h)     and     (\EE h : SpecH(h)) => Spec
   h records the previous value of x. *)
EXTENDS Naturals, TLAPS
VARIABLE x

Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x

InitH(h) == Init /\ h = x
NextH(h) == Next /\ h' = x
SpecH(h) == InitH(h) /\ [][NextH(h)]_<<x, h>>

H == INSTANCE AuxHistory WITH Init   <- LAMBDA u : u,
                              Update <- LAMBDA u, w, h : u
(* (h = x) /\ [][x' # x /\ h' = x]_<<h, x>> *)
Hist(h) == H!History(x, h)

(* The lemma is about a variable named g, as in step <1>2 below: PTL uses
   a cited ASSUME ... PROVE fact for the variable of the same name. *)
LEMMA Add == ASSUME NEW VARIABLE g PROVE Spec /\ Hist(g) => SpecH(g)
<1>1. Init /\ H!HistoryInit(x, g) => InitH(g)  BY DEF InitH, H!HistoryInit
<1>2. [Next]_x /\ [H!HistoryNext(x, g)]_<<g, x>> => [NextH(g)]_<<x, g>>
  BY DEF NextH, H!HistoryNext
<1> QED BY <1>1, <1>2, PTL DEF Spec, Hist, H!History, SpecH

THEOREM AddHistory == Spec => \EE h : SpecH(h)
<1>1. \EE h : Hist(h)  BY H!HistoryExists, AAElim DEF Hist
<1>2. ASSUME NEW VARIABLE g, Spec, Hist(g) PROVE \EE h : SpecH(h)
  <2>1. SpecH(g)  BY <1>2, Add, PTL
  <2> QED BY <2>1, EEIntro
<1> QED BY <1>1, <1>2, EEElim

LEMMA Remove == ASSUME NEW VARIABLE h PROVE SpecH(h) => Spec
<1>1. InitH(h) => Init  BY DEF InitH
<1>2. [NextH(h)]_<<x, h>> => [Next]_x  BY DEF NextH
<1> QED BY <1>1, <1>2, PTL DEF Spec, SpecH

THEOREM RemoveHistory == (\EE h : SpecH(h)) => Spec
BY Remove, EEElim
====
stderr: All [0-9]+ obligations proved
