---- MODULE OperatorArgument_test ----
(* Formulas passed as arguments of defined operators: after the
   definitions are expanded, a conjunction that was an argument is part of
   the enclosing conjunction, and [] applied to an argument <<A>>_v or
   [A]_v is the formula []<<A>>_v or [][A]_v, as if the formula had been
   written without the operators. *)
EXTENDS TLAPS
VARIABLES x
W(P, a) == [](a = a) /\ P
Always(P) == []P
Both(P, Q) == P /\ Q
Twice(Op(_, _), P, Q) == Op(P, Op(Q, P))

LEMMA L == ASSUME NEW VARIABLE h, [](h = 0), [](x = h) PROVE [](x = 0)
<1>1. h = 0 /\ x = h => x = 0  OBVIOUS
<1> QED BY <1>1, PTL

(* the same formula written without operators *)
THEOREM T0 == (\EE h : [](h = h) /\ ([](h = 0) /\ [](x = h))) => [](x = 0)
BY L, EEElim

(* a conjunction as argument *)
THEOREM T1 == (\EE h : W([](h = 0) /\ [](x = h), h)) => [](x = 0)
BY L, EEElim

(* conjunctions built by a second-order operator *)
THEOREM T2 == (\EE h : Twice(Both, [](h = 0), [](x = h))) => [](x = 0)
BY L, EEElim

(* [] applied to an argument <<A>>_v *)
C == INSTANCE AuxClock
THEOREM T3 == \EE t : (t = FALSE) /\ [][t' = ~t]_t /\ Always(<><<t' = ~t>>_t)
BY C!ClockExists DEF C!Clock, C!ClockInit, C!ClockNext, Always

(* a conjunction of the hypotheses of the fact as argument *)
LEMMA L2 == ASSUME NEW VARIABLE h PROVE Both([](h = 0), [](x = h)) => [](x = 0)
BY L, PTL DEF Both
THEOREM T4 == (\EE h : [](h = 0) /\ [](x = h)) => [](x = 0)
BY L2, EEElim
====
stderr: All [0-9]+ obligations proved
