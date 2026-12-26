------------------------- MODULE ClockExample -------------------------
(* A hidden variable that never stops.  See module AuxClock. *)
EXTENDS Naturals, TLAPS
Runs(n) == n = 0 /\ [][n' = n + 1]_n /\ []<><<n' = n + 1>>_n

C == INSTANCE AuxClock
H == INSTANCE AuxHistory WITH Init   <- LAMBDA u : 0,
                              Update <- LAMBDA u, w, h : h + 1

THEOREM \EE n : Runs(n)
<1>1. ASSUME NEW VARIABLE t, NEW VARIABLE h
      PROVE  C!Clock(t) /\ H!History(t, h) => Runs(h)
  <2>1. H!HistoryInit(t, h) => h = 0 /\ h \in Nat
    BY DEF H!HistoryInit
  <2>2. h \in Nat /\ [H!HistoryNext(t, h)]_<<h, t>>
          => /\ (h \in Nat)' /\ [h' = h + 1]_h
             /\ <<C!ClockNext(t)>>_t => <<h' = h + 1>>_h
    BY DEF H!HistoryNext, C!ClockNext
  <2>. QED  BY <2>1, <2>2, PTL DEF Runs, H!History, C!Clock
<1>2. SUFFICES ASSUME NEW VARIABLE t, C!Clock(t) PROVE \EE n : Runs(n)
  BY C!ClockExists, EEElim
<1>3. \EE h : H!History(t, h)   BY H!HistoryExists, AAElim
<1>4. SUFFICES ASSUME NEW VARIABLE h, H!History(t, h)
               PROVE  \EE n : Runs(n)
  BY <1>3, EEElim
<1>5. Runs(h)   BY <1>1, <1>2, <1>4, PTL
<1>. QED  BY <1>5, EEIntro
=======================================================================
