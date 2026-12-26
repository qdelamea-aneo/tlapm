--------------------------- MODULE AuxClock_proofs ---------------------------
(* The proofs of the theorems of module AuxClock, from the axiom INSERT:     *)
(* one step is inserted before each step of the behavior.                    *)
EXTENDS AuxClock, AuxKernel

LEMMA PaceOf == ASSUME NEW VARIABLE x PROVE \EE t : Pace(x, t)
<1>1. \EE s : Insert(x, 1, s)
  <2>1. [](1 \in Nat \ {0}) => \EE s : Insert(x, 1, s)  BY InsertExists, AAElim
  <2>2. 1 \in Nat \ {0}  OBVIOUS
  <2>. QED BY <2>1, <2>2, PTL
<1>2. ASSUME NEW VARIABLE s PROVE Insert(x, 1, s) => \EE t : Pace(x, t)
  <2>. DEFINE t == (s = 0)
              A == [IF s = 0 THEN s' = 1' ELSE x' = x /\ s' = s - 1]_<<s, x>>
  <2>1. s = 1 => s \in {0, 1} /\ ClockInit(t)  BY DEF ClockInit
  <2>2. s \in {0, 1} /\ A => /\ (s \in {0, 1})'
                             /\ [PaceNext(x, t)]_<<t, x>>
                             /\ <<s = 0>>_s => <<ClockNext(t)>>_t
    BY DEF PaceNext, ClockNext
  <2>3. Insert(x, 1, s) => Pace(x, t)
    BY <2>1, <2>2, PTL DEF Insert, Pace
  <2>. QED BY <2>3, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

THEOREM PaceExists_proved == \AA x : \EE t : Pace(x, t)
BY PaceOf, AAIntro

THEOREM ClockExists_proved == \EE t : Clock(t)
<1>1. \EE t : Pace(0, t)  BY PaceExists_proved, AAElim    (* nothing else changes *)
<1>2. ASSUME NEW VARIABLE t PROVE Pace(0, t) => \EE s : Clock(s)
  <2>1. [PaceNext(0, t)]_<<t, 0>> => [ClockNext(t)]_t  BY DEF PaceNext, ClockNext
  <2>2. Pace(0, t) => Clock(t)  BY <2>1, PTL DEF Pace, Clock
  <2>. QED BY <2>2, EEIntro
<1>. QED BY <1>1, <1>2, EEElim
=============================================================================
