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

(* the formula that the rule EEHistory provides *)
Hist(h) == (h = x) /\ [][x' # x /\ h' = x]_<<h, x>>

(* The lemma is about a variable named g, as in step <1>2 below: PTL uses
   a cited ASSUME ... PROVE fact for the variable of the same name. *)
LEMMA Add == ASSUME NEW VARIABLE g PROVE Spec /\ Hist(g) => SpecH(g)
<1>1. Init /\ g = x => InitH(g)  BY DEF InitH
<1>2. [Next]_x /\ [x' # x /\ g' = x]_<<g, x>> => [NextH(g)]_<<x, g>>
  BY DEF NextH
<1> QED BY <1>1, <1>2, PTL DEF Spec, Hist, SpecH

THEOREM AddHistory == Spec => \EE h : SpecH(h)
<1>1. \EE h : Hist(h)  BY EEHistory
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
