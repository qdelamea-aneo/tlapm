---- MODULE StutterRefinement_test ----
(* A refinement that needs a stuttering variable (Lamport and Merz,
   "Auxiliary Variables in TLA+", section 5, reduced to one added step).

   Spec: a counter x that is incremented.  Fine(m): the same counter with
   a hidden phase m; an increment takes two steps, the first of which
   (m goes from 0 to 1) leaves x unchanged.  Spec implements
   \EE m : Fine(m), but no value can be given to m on the behaviors of
   Spec as they are: when x is incremented at every step, there is no step
   for the first phase.  The rule EEPace provides it: a variable t that
   changes at every step, x changing only in the steps from t = TRUE.
   The phase is then a history variable: 1 after a step that leaves x
   unchanged, 0 after an increment. *)
EXTENDS Naturals, TLAPS
VARIABLE x

Spec == x = 0 /\ [][x' = x + 1]_x

Half(m) == m = 0 /\ m' = 1 /\ x' = x
Full(m) == m = 1 /\ m' = 0 /\ x' = x + 1
Fine(m) == m = 0 /\ x = 0 /\ [][Half(m) \/ Full(m)]_<<x, m>>

Pace(t) == /\ t = FALSE
           /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
           /\ []<><<t' = ~t>>_t
Phase(t, m) == /\ m = 0
               /\ [][m' = IF x' # x THEN 0 ELSE 1]_<<m, x, t>>

LEMMA Simulation ==
  ASSUME NEW VARIABLE t, NEW VARIABLE h
  PROVE  Spec /\ Pace(t) /\ Phase(t, h) => Fine(h)
<1> DEFINE I == t \in BOOLEAN /\ h \in {0, 1} /\ (t => h = 1)
           Nxt == /\ [x' = x + 1]_x
                  /\ [t' = ~t /\ (t \/ x' = x)]_<<t, x>>
                  /\ [h' = IF x' # x THEN 0 ELSE 1]_<<h, x, t>>
<1>1. t = FALSE /\ h = 0 => I  OBVIOUS
<1>2. I /\ Nxt => I'  OBVIOUS
<1>3. I /\ Nxt => [Half(h) \/ Full(h)]_<<x, h>>  BY DEF Half, Full
<1> HIDE DEF I
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec, Pace, Phase, Fine

THEOREM Refines == Spec => \EE m : Fine(m)
<1>1. \EE t : Pace(t)  BY EEPace
<1>2. ASSUME NEW VARIABLE t PROVE Spec /\ Pace(t) => \EE m : Fine(m)
  <2>1. \EE h : Phase(t, h)  BY EEHistory
  <2>2. ASSUME NEW VARIABLE h
        PROVE  Spec /\ Pace(t) /\ Phase(t, h) => \EE m : Fine(m)
    <3>1. Spec /\ Pace(t) /\ Phase(t, h) => Fine(h)  BY Simulation, PTL
    <3> QED BY <3>1, EEIntro
  <2> QED BY <2>1, <2>2, EEElim
<1> QED BY <1>1, <1>2, EEElim

(* The converse needs no auxiliary variable. *)
THEOREM Converse == (\EE m : Fine(m)) => Spec
<1>1. ASSUME NEW VARIABLE m PROVE Fine(m) => Spec
  <2>1. [Half(m) \/ Full(m)]_<<x, m>> => [x' = x + 1]_x  BY DEF Half, Full
  <2> QED BY <2>1, PTL DEF Fine, Spec
<1> QED BY <1>1, EEElim
====
stderr: All [0-9]+ obligations proved
