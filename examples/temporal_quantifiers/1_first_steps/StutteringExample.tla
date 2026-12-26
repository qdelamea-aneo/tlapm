---------------------- MODULE StutteringExample ----------------------
(* A stuttering variable: the specification makes more steps than the
   implementation.  See module AuxStuttering. *)
EXTENDS Integers, TLAPS
VARIABLE h
Hours      == h \in 0..23 /\ [][h' = (h + 1) % 24]_h
Minutes(m) == /\ h \in 0..23 /\ m \in 0..59
              /\ [][/\ m' = (m + 1) % 60
                    /\ h' = IF m = 59 THEN (h + 1) % 24 ELSE h
                   ]_<<h, m>>

S == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 59,
                                 Count     <- LAMBDA u, w : 59

THEOREM Hours => \EE m : Minutes(m)
<1>1. \EE s : S!After(h, s)
  <2>1. S!Countable(h) => \EE s : S!After(h, s)
    BY S!AfterExists, AAElim
  <2>2. S!CountableInit(h) /\ S!CountableNext(h)
    BY DEF S!CountableInit, S!CountableNext
  <2>. QED  BY <2>1, <2>2, PTL DEF S!Countable
<1>2. ASSUME NEW VARIABLE s
      PROVE  S!After(h, s) => (Hours => \EE m : Minutes(m))
  <2>1. S!AfterInit(h, s) => s \in 0..59 /\ 59 - s \in 0..59
    BY DEF S!AfterInit
  <2>2. /\ s \in 0..59 /\ [h' = (h + 1) % 24]_h
        /\ [S!AfterNext(h, s)]_<<s, h>>
        => /\ (s \in 0..59)'
           /\ [/\ (59 - s)' = ((59 - s) + 1) % 60
               /\ h' = IF 59 - s = 59 THEN (h + 1) % 24 ELSE h
              ]_<<h, 59 - s>>
    BY DEF S!AfterNext
  <2>3. S!After(h, s) /\ Hours => Minutes(59 - s)
    BY <2>1, <2>2, PTL DEF S!After, Hours, Minutes
  <2>. QED  BY <2>3, EEIntro
<1>. QED  BY <1>1, <1>2, EEElim
======================================================================
