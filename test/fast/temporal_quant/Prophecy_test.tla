----------------------------- MODULE Prophecy_test ----------------------------
(* A refinement with a prophecy variable: SendInt2 chooses the value one step
   before it is sent.  The proof is written with implications instead of
   assumptions, so that PTL can use every step, and introduces the hidden
   variable z by an equation (last step of <1>3).  *)
EXTENDS SendInt1, TLAPS
I2(z) == INSTANCE SendInt2
P == INSTANCE AuxProphecy WITH Values <- Int,
                               Uses   <- LAMBDA u, w : TRUE,
                               Good   <- LAMBDA i, u, w : u = NotInt => w = i
zbar(p) == IF x = NotInt THEN p ELSE NotInt
LEMMA NI == NotInt \notin Int   BY NoSetContainsEverything DEF NotInt

THEOREM Refines == Spec => \EE z : I2(z)!Spec
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)
  BY P!ProphecyExists, AAElim
<1>2. Spec => \EE p : P!Prophecy(x, p)
  <2>1. [Next]_x => [P!PossibleNext(x)]_x
    BY NI DEF Next, Send, Rcv, P!PossibleNext
  <2>2. P!PossibleInit  BY 0 \in Int DEF P!PossibleInit
  <2>. QED BY <2>1, <2>2, <1>1, PTL DEF Spec, P!Possible
<1>3. ASSUME NEW VARIABLE p PROVE Spec /\ P!Prophecy(x, p) => \EE z : I2(z)!Spec
  <2>1. ASSUME NEW VARIABLE z
        PROVE  Spec /\ P!Prophecy(x, p) /\ [](z = zbar(p)) => I2(z)!Spec
    <3>0. I2(z)!NotInt = NotInt  BY DEF I2!NotInt, NotInt
    <3>1. Init /\ P!ProphecyInit(p) /\ z = zbar(p) => I2(z)!Init
      BY <3>0 DEF Init, zbar, I2!Init, P!ProphecyInit
    <3>2. z = zbar(p) /\ (z = zbar(p))' /\ [Next]_x
            /\ [P!ProphecyNext(x, p)]_<<p, x>> => [I2(z)!Next]_<<x, z>>
      BY <3>0, NI DEF Next, P!ProphecyNext, Send, Rcv, zbar, I2!Next, I2!Send, I2!Rcv
    <3>. QED BY <3>1, <3>2, PTL DEF Spec, P!Prophecy, I2!Spec
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>2, <1>3, EEElim
=============================================================================
stderr: All [0-9]+ obligations proved
