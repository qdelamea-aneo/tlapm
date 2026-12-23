----------------------------- MODULE Prophecy_test ----------------------------
(* Same theorem as SendIntEE, but written as users write TLAPS proofs: one
   self-contained proof, action-level steps inline, implications instead of
   assumptions so that every scope stays "Always", and NO citation of a lemma
   with NEW VARIABLE parameters.  Needs the "hypothesis-flattening" variants of
   EEIntro/EEElim proposed in the review (marked RULE+).                    *)
EXTENDS SendInt1, TLAPS
I2(z) == INSTANCE SendInt2
P(i)  == Send => x' = i
PR(p) == p \in Int /\ [][x' # x /\ P(p) /\ p' \in Int]_<<p, x>>
zbar(p) == IF x = NotInt THEN p ELSE NotInt
LEMMA NI == NotInt \notin Int   BY NoSetContainsEverything DEF NotInt

THEOREM Refines == Spec => \EE z : I2(z)!Spec
<1>1. (Int # {}) /\ [][\E i \in Int : P(i)]_x => \EE p : PR(p)
  BY EEProphecy DEF PR
<1>2. Spec => \EE p : PR(p)
  <2>1. Next => \E i \in Int : P(i)
    <3>1. CASE Send   BY <3>1 DEF Send, P
    <3>2. CASE ~Send  BY <3>2, 0 \in Int DEF P
    <3>. QED BY <3>1, <3>2
  <2>2. Int # {}  OBVIOUS
  <2>. QED BY <2>1, <2>2, <1>1, PTL DEF Spec
<1>3. ASSUME NEW VARIABLE p PROVE Spec /\ PR(p) => \EE z : I2(z)!Spec
  <2>1. ASSUME NEW VARIABLE z
        PROVE  Spec /\ PR(p) /\ [](z = zbar(p)) => I2(z)!Spec
    <3>0. I2(z)!NotInt = NotInt  BY DEF I2!NotInt, NotInt
    <3>1. Init /\ p \in Int /\ z = zbar(p) => I2(z)!Init
      BY <3>0 DEF Init, zbar, I2!Init
    <3>2. z = zbar(p) /\ (z = zbar(p))' /\ [Next]_x
            /\ [x' # x /\ P(p) /\ p' \in Int]_<<p, x>> => [I2(z)!Next]_<<x, z>>
      BY <3>0, NI DEF Next, P, Send, Rcv, zbar, I2!Next, I2!Send, I2!Rcv
    <3>. QED BY <3>1, <3>2, PTL DEF Spec, PR, I2!Spec
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>2, <1>3, EEElim
=============================================================================
stderr: All [0-9]+ obligations proved
