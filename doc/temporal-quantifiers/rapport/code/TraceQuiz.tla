------------------------------ MODULE TraceQuiz ------------------------------
(* Le passe et le futur lus dans une seule fonction t, donnee par TRACE :     *)
(*   shown = les valeurs t[0], ..., t[c] deja prises par x, sauf 0            *)
(* AuxHistory n'est pas utilise.                                              *)
EXTENDS AuxKernel
VARIABLE x

Low(last)  == INSTANCE QuizLow
Mem(shown) == INSTANCE QuizMemoire

Vus(t, c) == {t[n] : n \in 0..c} \ {0}

LEMMA Refinement ==
  ASSUME NEW VARIABLE last, NEW VARIABLE c, NEW VARIABLE t
  PROVE  Low(last)!Spec /\ Trace(x, c, t) => Mem(Vus(t, c))!Spec
<1>. DEFINE Inv  == /\ x \in Nat /\ last \in Nat /\ c \in Nat
                    /\ \A i \in Vus(t, c) : i \in Nat /\ i =< last
            Step == /\ [Low(last)!Next]_<<x, last>>
                    /\ [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
                    /\ x = t[c] /\ (x = t[c])'
<1>1. Low(last)!Init /\ c = 0 /\ x = t[c] => Inv /\ Mem(Vus(t, c))!Init
  BY DEF Low!Init, Mem!Init, Vus
<1>2. Inv /\ Step /\ x' # x => Vus(t, c)' = Vus(t, c) \cup ({x'} \ {0})
  <2>1. SUFFICES ASSUME Inv, Step, x' # x
                 PROVE  Vus(t, c)' = Vus(t, c) \cup ({x'} \ {0})
    OBVIOUS
  <2>2. t' = t /\ c' = c + 1 /\ x' = t[c + 1] /\ c \in Nat  BY <2>1
  <2>3. 0..(c + 1) = (0..c) \cup {c + 1}  BY <2>2
  <2>. QED BY <2>2, <2>3 DEF Vus
<1>3. Inv /\ Step /\ x' = x => UNCHANGED <<x, Vus(t, c)>>  OBVIOUS
<1>4. Inv /\ Step => Inv'
  BY <1>2, <1>3 DEF Low!Next, Low!Show, Low!Clear
<1>5. Inv /\ Step => [Mem(Vus(t, c))!Next]_<<x, Vus(t, c)>>
  <2>1. SUFFICES ASSUME Inv, Step, x' # x  PROVE Mem(Vus(t, c))!Next
    BY <1>3
  <2>2. CASE Low(last)!Show
    <3>1. x = 0 /\ x' \in Nat \ {0} /\ x' \notin Vus(t, c)
      BY <2>1, <2>2 DEF Low!Show
    <3>. QED BY <1>2, <2>1, <3>1 DEF Mem!Next, Mem!Show
  <2>3. CASE Low(last)!Clear
    BY <1>2, <2>1, <2>3 DEF Low!Clear, Mem!Next, Mem!Clear
  <2>. QED BY <2>1, <2>2, <2>3 DEF Low!Next
<1>. HIDE DEF Inv
<1>. QED BY <1>1, <1>4, <1>5, PTL DEF Low!Spec, Mem!Spec, Trace

THEOREM Implements == (\EE last : Low(last)!Spec) => \EE shown : Mem(shown)!Spec
<1>1. SUFFICES ASSUME NEW VARIABLE last, Low(last)!Spec
               PROVE  \EE shown : Mem(shown)!Spec
  BY EEElim
<1>2. \EE c, t : Trace(x, c, t)  BY TraceExists, AAElim
<1>3. SUFFICES ASSUME NEW VARIABLE c, NEW VARIABLE t, Trace(x, c, t)
               PROVE  \EE shown : Mem(shown)!Spec
  BY <1>2, EEElim
<1>4. Mem(Vus(t, c))!Spec  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
==============================================================================
