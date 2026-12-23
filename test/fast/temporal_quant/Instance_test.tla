------------------------------- MODULE Instance_test -------------------------------
(* Hiding the variable of an instantiated module (INSTANCE with a parameter)
   whose specification has a fairness condition: the witness is a state
   function.  (Experiment D of the usability review.) *)
EXTENDS Naturals, TLAPS
CONSTANT N
ASSUME NNat == N \in Nat
VARIABLES out, k
Inner(q) == INSTANCE InnerQ
Spec     == \EE q : Inner(q)!Spec

LStep == /\ 2*k + out < N
         /\ out' = 1 - out
         /\ k' = k + out
LowSpec == out = 0 /\ k = 0 /\ [][LStep]_<<out, k>> /\ WF_<<out, k>>(LStep)
qbar == 2*k + out
TypeOK == out \in {0,1} /\ k \in Nat

LEMMA Typing == LowSpec => []TypeOK
<1>1. TypeOK /\ [LStep]_<<out, k>> => TypeOK'  BY DEF TypeOK, LStep
<1>2. out = 0 /\ k = 0 => TypeOK  BY DEF TypeOK
<1>. QED BY <1>1, <1>2, PTL DEF LowSpec

(* ordinary refinement proof, with an eigenvariable q and [](q = qbar) *)
LEMMA Ref == ASSUME NEW VARIABLE q PROVE LowSpec /\ [](q = qbar) => Inner(q)!Spec
<1>1. out = 0 /\ k = 0 /\ q = qbar => Inner(q)!Init
  BY DEF qbar, Inner!Init
<1>2. TypeOK /\ q = qbar /\ (q = qbar)' /\ [LStep]_<<out, k>> => [Inner(q)!Step]_<<out, q>>
  BY NNat DEF TypeOK, qbar, LStep, Inner!Step
<1>3. TypeOK /\ q = qbar /\ (q = qbar)' /\ <<LStep>>_<<out, k>> => <<Inner(q)!Step>>_<<out, q>>
  BY NNat DEF TypeOK, qbar, LStep, Inner!Step
<1>4. TypeOK /\ q = qbar /\ Inner(q)!En => ENABLED <<LStep>>_<<out, k>>
  <2>1. Inner(q)!En => q < N   BY ExpandENABLED DEF Inner!En
  <2>2. ASSUME TypeOK, q = qbar, q < N PROVE ENABLED <<LStep>>_<<out, k>>
    <3>1. (1 - out) # out  BY <2>2 DEF TypeOK
    <3>. QED BY <3>1, <2>2, ExpandENABLED DEF LStep, qbar
  <2>. QED BY <2>1, <2>2
<1>5. LowSpec => []TypeOK  BY Typing
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF LowSpec, Inner!Spec, Inner!En

THEOREM Hide == LowSpec => Spec
<1>1. ASSUME LowSpec PROVE \EE q : Inner(q)!Spec
  <2>1. ASSUME NEW VARIABLE q, [](q = qbar) PROVE Inner(q)!Spec
    BY <1>1, <2>1, Ref, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, PTL DEF Spec
=============================================================================
stderr: All [0-9]+ obligations proved
