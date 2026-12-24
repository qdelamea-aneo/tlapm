---- MODULE WrapMidT ----
(* Auxiliary module of the tests *wrapper*_stest.tla: it instantiates
   WrapInner and extends TLAPS.  Everything here is correct: H implies
   that x changes infinitely often. *)
EXTENDS TLAPS
VARIABLE x
I(q) == INSTANCE WrapInner
H == \EE q : I(q)!Fair
HS == \EE q : I(q)!SFair
HE == \EE q : I(q)!En
THEOREM Live == H => []<><<TRUE>>_x
<1>1. ASSUME NEW VARIABLE q PROVE I(q)!Fair => []<><<TRUE>>_x
  <2>1. I(q)!En
    <3>1. x # ~x  OBVIOUS
    <3> QED BY <3>1, ExpandENABLED DEF I!En, I!Flip
  <2>2. <<I(q)!Flip>>_<<x, q>> => <<TRUE>>_x  BY DEF I!Flip
  <2> QED BY <2>1, <2>2, PTL DEF I!Fair, I!En
<1>2. (\EE q : I(q)!Fair) => []<><<TRUE>>_x  BY <1>1, EEElim
<1> QED BY <1>2, PTL DEF H
====
