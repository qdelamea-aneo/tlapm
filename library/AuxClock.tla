------------------------------ MODULE AuxClock ------------------------------
(***************************************************************************)
(* CLOCKS: a hidden Boolean variable t that changes again and again, also  *)
(* when all the other variables have stopped.                              *)
(*                                                                         *)
(* Use Clock(t) when a hidden variable must go on for ever: define it with *)
(* AuxHistory as a function of the steps of t.  Use Pace(x, t) if, in      *)
(* addition, some steps must leave x unchanged: x changes only when t goes *)
(* from TRUE to FALSE, so there is at least one inserted step before each  *)
(* change of x.  As in module AuxStuttering, x must then be the tuple of   *)
(* all variables.                                                          *)
(*                                                                         *)
(* EXAMPLE.  A hidden counter that never stops, whatever the visible       *)
(* variable does.                                                          *)
(*                                                                         *)
(*   Runs(n) == n = 0 /\ [][n' = n + 1]_n /\ []<><<n' = n + 1>>_n          *)
(*                                                                         *)
(*   C == INSTANCE AuxClock                                                *)
(*   H == INSTANCE AuxHistory WITH Init   <- LAMBDA u : 0,                 *)
(*                                 Update <- LAMBDA u, w, h : h + 1        *)
(*                                                                         *)
(*   THEOREM \EE n : Runs(n)                                               *)
(*   <1>1. SUFFICES ASSUME NEW VARIABLE t, C!Clock(t) PROVE \EE n : Runs(n)*)
(*     BY C!ClockExists, EEElim                                            *)
(*   <1>2. \EE h : H!History(t, h)   BY H!HistoryExists, AAElim            *)
(*   <1>3. SUFFICES ASSUME NEW VARIABLE h, H!History(t, h)                 *)
(*                  PROVE  \EE n : Runs(n)                                 *)
(*     BY <1>2, EEElim                                                     *)
(*   <1>4. H!HistoryInit(t, h) => h = 0 /\ h \in Nat                       *)
(*     BY DEF H!HistoryInit                                                *)
(*   <1>5. h \in Nat /\ [H!HistoryNext(t, h)]_<<h, t>>                     *)
(*           => /\ (h \in Nat)' /\ [h' = h + 1]_h                          *)
(*              /\ <<C!ClockNext(t)>>_t => <<h' = h + 1>>_h                *)
(*     BY DEF H!HistoryNext, C!ClockNext                                   *)
(*   <1>6. Runs(h)                                                         *)
(*     BY <1>1, <1>3, <1>4, <1>5, PTL DEF Runs, H!History, C!Clock         *)
(*   <1>. QED  BY <1>6, EEIntro                                            *)
(***************************************************************************)
ClockInit(t) == t = FALSE
ClockNext(t) == t' = ~t
Clock(t)     == ClockInit(t) /\ [][ClockNext(t)]_t /\ []<><<ClockNext(t)>>_t

THEOREM ClockExists == \EE t : Clock(t)

PaceNext(x, t) == t' = ~t /\ (t \/ x' = x)
Pace(x, t)     == ClockInit(t) /\ [][PaceNext(x, t)]_<<t, x>> /\ []<><<ClockNext(t)>>_t

THEOREM PaceExists == \AA x : \EE t : Pace(x, t)
=============================================================================
