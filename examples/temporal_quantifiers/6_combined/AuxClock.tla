------------------------------- MODULE AuxClock -------------------------------
(* A clock that ticks at every step, forever, also when x no longer changes;   *)
(* x changes only when t goes from TRUE to FALSE.  From the axiom INSERT.      *)
EXTENDS AuxKernel

Pace(x, t) == /\ t = FALSE
              /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
              /\ []<><<t' = ~t>>_t
Clock(t)   == (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t

LEMMA PaceOf == ASSUME NEW VARIABLE x PROVE \EE t : Pace(x, t)
<1>1. \EE k : [](k = 1)
  <2>1. ASSUME NEW VARIABLE k PROVE [](k = 1) => [](k = 1)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE k PROVE [](k = 1) => \EE s : Insert(x, k, s)
  <2>1. k = 1 => k \in Nat \ {0}  OBVIOUS
  <2>2. [](k \in Nat \ {0}) => \EE s : Insert(x, k, s)  BY InsertExists, AAElim
  <2>. QED BY <2>1, <2>2, PTL
<1>3. ASSUME NEW VARIABLE k, NEW VARIABLE s
      PROVE  Insert(x, k, s) => ([](k = 1) => \EE t : Pace(x, t))
  <2>1. ASSUME NEW VARIABLE t
        PROVE  Insert(x, k, s) /\ [](k = 1) /\ [](t = (s = 0)) => Pace(x, t)
    <3>1. k = 1 /\ s = k /\ t = (s = 0) => s \in {0, 1} /\ t = FALSE  OBVIOUS
    <3>. DEFINE A == [IF s = 0 THEN s' = k' ELSE x' = x /\ s' = s - 1]_<<s, x>>
    <3>2. s \in {0, 1} /\ A /\ (k = 1)' => (s \in {0, 1})'  OBVIOUS
    <3>3. s \in {0, 1} /\ A /\ (k = 1)' /\ t = (s = 0) /\ (t = (s = 0))'
            => [t' = ~t /\ (t \/ x' = x)]_<<t, x>>
      OBVIOUS
    <3>4. s \in {0, 1} /\ A /\ (k = 1)' /\ t = (s = 0) /\ (t = (s = 0))' /\ <<s = 0>>_s
            => <<t' = ~t>>_t
      OBVIOUS
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, PTL DEF Insert, Pace
  <2>. QED BY <2>1, EEIntro
<1>4. ASSUME NEW VARIABLE k PROVE [](k = 1) => \EE t : Pace(x, t)
  <2>1. ASSUME NEW VARIABLE s PROVE Insert(x, k, s) => ([](k = 1) => \EE t : Pace(x, t))
    BY <1>3, PTL
  <2>2. (\EE s : Insert(x, k, s)) => ([](k = 1) => \EE t : Pace(x, t))
    BY <2>1, EEElim
  <2>. QED BY <1>2, <2>2, PTL
<1>. QED BY <1>1, <1>4, EEElim


THEOREM PaceExists == \AA x : \EE t : Pace(x, t)
BY PaceOf, AAIntro

THEOREM ClockExists == \EE t : Clock(t)
<1>1. ASSUME NEW VARIABLE x PROVE \EE t : Clock(t)
  <2>1. \EE t : Pace(x, t)  BY PaceOf, PTL
  <2>2. ASSUME NEW VARIABLE t PROVE Pace(x, t) => \EE s : Clock(s)
    <3>1. [t' = ~t /\ (t \/ x' = x)]_<<t, x>> => [t' = ~t]_t  OBVIOUS
    <3>2. Pace(x, t) => Clock(t)  BY <3>1, PTL DEF Pace, Clock
    <3>. QED BY <3>2, EEIntro
  <2>. QED BY <2>1, <2>2, EEElim
<1>2. \EE x : [](x = 0)                      (* any variable will do *)
  <2>1. ASSUME NEW VARIABLE x PROVE [](x = 0) => [](x = 0)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, <1>2, EEElim
================================================================================
