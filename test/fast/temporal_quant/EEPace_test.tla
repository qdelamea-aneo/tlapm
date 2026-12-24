---- MODULE EEPace_test ----
(* The rule EEPace: the forms that it accepts. *)
EXTENDS TLAPS, Naturals
VARIABLES x, y
CONSTANT c

THEOREM P1 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* through definitions; the conjuncts, the disjuncts and the equations in
   another order; the subscript <<v, t>> *)
Tick(t, v) == (v = v' \/ t) /\ (~t) = t'
Pace(t, v) == /\ []<><<t' = ~t>>_t
              /\ [][Tick(t, v)]_<<v, t>>
              /\ FALSE = t
THEOREM P2 == \EE s : Pace(s, x)
BY EEPace

(* v is a tuple: <<t, x, y>> is read as <<t, <<x, y>>>> *)
THEOREM P3 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ <<x, y>>' = <<x, y>>)]_<<t, x, y>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

THEOREM P4 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ UNCHANGED <<x, y>>)]_<<t, <<x, y>>>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

THEOREM P5 == \EE t : /\ t = FALSE
                      /\ [][t' = ~t /\ (t \/ UNCHANGED x)]_<<t, x>>
                      /\ []<><<t' = ~t>>_t
BY EEPace

(* v is any state function without t: an expression, an ENABLED formula,
   a constant *)
THEOREM P6 == \EE t : Pace(t, IF ENABLED (x' # y) THEN x + 1 ELSE {y})
BY EEPace

THEOREM P7 == \EE t : Pace(t, c)
BY EEPace

(* antecedents of the goal are ignored *)
THEOREM P8 == [](x = 0) => \EE t : Pace(t, <<x, y>>)
BY EEPace

THEOREM P9 == ASSUME NEW VARIABLE z PROVE \EE t : Pace(t, <<x, z>>)
BY EEPace

(* The formula of EEClock follows from that of EEPace. *)
Clock(t) == (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t
PaceX(t) == /\ t = FALSE
            /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
            /\ []<><<t' = ~t>>_t
THEOREM P10 == \EE s : Clock(s)
<1>1. \EE t : PaceX(t)  BY EEPace
<1>2. ASSUME NEW VARIABLE t PROVE PaceX(t) => \EE s : Clock(s)
  <2>1. [t' = ~t /\ (t \/ x' = x)]_<<t, x>> => [t' = ~t]_t  OBVIOUS
  <2>2. PaceX(t) => Clock(t)  BY <2>1, PTL DEF PaceX, Clock
  <2> QED BY <2>2, EEIntro
<1> QED BY <1>1, <1>2, EEElim
====
stderr: All [0-9]+ obligations proved
