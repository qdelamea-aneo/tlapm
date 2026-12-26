------------------------------ MODULE SendIntP ------------------------------
(* The SendInt example of "Auxiliary Variables in TLA+" (Lamport & Merz,    *)
(* sections 4.1-4.2), with hiding.  SendInt1 chooses a value when it sends  *)
(* it; SendInt2 chooses it in advance, in the variable z.                   *)
(*    AddProphecy     Spec => \EE p : SpecP(p)                              *)
(*    RemoveProphecy  (\EE p : SpecP(p)) => Spec                            *)
(*    Refinement      SpecP(p) => I2(zbar(p))!Spec                          *)
(*    Equivalence     Spec <=> \EE z : I2(z)!Spec                           *)
(* SpecP is the specification SpecP of module SendInt1P of the paper.       *)
EXTENDS SendInt1, TLAPS

I2(z) == INSTANCE SendInt2

Pi        == Int
InitP(p)  == Init /\ p \in Pi
SendP(p)  == Send /\ x' = p /\ p' \in Pi
RcvP(p)   == Rcv /\ p' = p
NextP(p)  == SendP(p) \/ RcvP(p)
SpecP(p)  == InitP(p) /\ [][NextP(p)]_<<x, p>>

(* The formula provided by the rule EEProphecy: guard Send. *)
Pred(p) == /\ p \in Pi
           /\ [][/\ x' # x
                 /\ IF Send THEN x' = p /\ p' \in Pi ELSE p' = p]_<<p, x>>

zbar(p) == IF x = NotInt THEN p ELSE NotInt

LEMMA NI == NotInt \notin Int  BY NoSetContainsEverything DEF NotInt
-----------------------------------------------------------------------------
THEOREM AddProphecy == Spec => \EE p : SpecP(p)
<1>1. Spec => (Pi # {}) /\ [][Send => \E i \in Pi : x' = i]_x
  <2>1. Send => \E i \in Pi : x' = i  BY DEF Send, Pi
  <2>2. Pi # {}  BY DEF Pi
  <2> QED BY <2>1, <2>2, PTL
<1>2. (Pi # {}) /\ [][Send => \E i \in Pi : x' = i]_x => \EE p : Pred(p)
  BY EEProphecy
<1>3. Spec => \EE p : Pred(p)  BY <1>1, <1>2, PTL
<1>4. ASSUME NEW VARIABLE q PROVE Spec /\ Pred(q) => \EE p : SpecP(p)
  <2>1. Init /\ q \in Pi => InitP(q)  BY DEF InitP
  <2>2. /\ [Next]_x
        /\ [/\ x' # x
            /\ IF Send THEN x' = q /\ q' \in Pi ELSE q' = q]_<<q, x>>
        => [NextP(q)]_<<x, q>>
    BY DEF Next, NextP, SendP, RcvP
  <2>3. Spec /\ Pred(q) => SpecP(q)
    BY <2>1, <2>2, PTL DEF Spec, Pred, SpecP
  <2>4. SUFFICES ASSUME Spec /\ Pred(q) PROVE \EE p : SpecP(p)  OBVIOUS
  <2>5. SpecP(q)  BY <2>3, <2>4, PTL
  <2> QED BY <2>5, EEIntro
<1> QED BY <1>3, <1>4, EEElim

THEOREM RemoveProphecy == (\EE p : SpecP(p)) => Spec
<1>1. ASSUME NEW VARIABLE q PROVE SpecP(q) => Spec
  <2>1. InitP(q) => Init  BY DEF InitP
  <2>2. [NextP(q)]_<<x, q>> => [Next]_x  BY DEF Next, NextP, SendP, RcvP
  <2> QED BY <2>1, <2>2, PTL DEF Spec, SpecP
<1> QED BY <1>1, EEElim

THEOREM Refinement ==
  ASSUME NEW VARIABLE q, NEW VARIABLE w
  PROVE  SpecP(q) /\ [](w = zbar(q)) => I2(w)!Spec
<1>0. I2(w)!NotInt = NotInt  BY DEF I2!NotInt, NotInt
<1>1. InitP(q) /\ w = zbar(q) => I2(w)!Init
  BY <1>0 DEF InitP, Init, Pi, zbar, I2!Init
<1>2. q \in Pi /\ w = zbar(q) /\ (w = zbar(q))' /\ [NextP(q)]_<<x, q>>
        => [I2(w)!Next]_<<x, w>>
  BY <1>0, NI DEF NextP, SendP, RcvP, Send, Rcv, Pi, zbar,
                  I2!Next, I2!Send, I2!Rcv
<1>3. InitP(q) => q \in Pi  BY DEF InitP
<1>4. q \in Pi /\ [NextP(q)]_<<x, q>> => (q \in Pi)'
  BY DEF NextP, SendP, RcvP
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF SpecP, I2!Spec

THEOREM Implements == Spec => \EE z : I2(z)!Spec
<1>1. ASSUME NEW VARIABLE q PROVE SpecP(q) => \EE z : I2(z)!Spec
  <2>1. ASSUME NEW VARIABLE w
        PROVE  SpecP(q) /\ [](w = zbar(q)) => I2(w)!Spec
    BY Refinement, PTL
  <2> QED BY <2>1, EEIntro
<1> QED BY <1>1, AddProphecy, EEElim

THEOREM Converse == (\EE z : I2(z)!Spec) => Spec
<1>1. ASSUME NEW VARIABLE w PROVE I2(w)!Spec => Spec
  <2> DEFINE T == x = NotInt => w \in Int
  <2>0. I2(w)!NotInt = NotInt  BY DEF I2!NotInt, NotInt
  <2>1. I2(w)!Init => Init /\ T  BY <2>0 DEF Init, I2!Init
  <2>2. T /\ [I2(w)!Next]_<<x, w>> => T' /\ [Next]_x
    BY <2>0, NI DEF I2!Next, I2!Send, I2!Rcv, Next, Send, Rcv
  <2> HIDE DEF T
  <2> QED BY <2>1, <2>2, PTL DEF I2!Spec, Spec
<1> QED BY <1>1, EEElim

THEOREM Equivalence == Spec <=> \EE z : I2(z)!Spec
BY Implements, Converse, PTL
=============================================================================
