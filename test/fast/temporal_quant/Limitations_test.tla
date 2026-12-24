---- MODULE Limitations_test ----
(* The ways around the known limitations of the rules that the
   documentation in TLAPS.tla gives. *)
EXTENDS Naturals, TLAPS
VARIABLES x, y

(* A lemma with a constant parameter before its variable: restated as a
   step for the constant at hand. *)
H(h, n) == [](h = x) /\ [](h = n)
LEMMA L == ASSUME NEW n, NEW VARIABLE h PROVE H(h, n) => [](x = n)
<1>1. h = x /\ h = n => x = n  OBVIOUS
<1> QED BY <1>1, PTL DEF H

(* the PTL backend uses L for a constant and a variable that have the
   names of its parameters *)
THEOREM T1 == ASSUME NEW n PROVE (\EE h : H(h, n)) => [](x = n)
<1>1. ASSUME NEW VARIABLE h PROVE H(h, n) => [](x = n)
  BY L, PTL
<1> QED BY <1>1, EEElim

(* for another constant, the step is proved like the lemma *)
THEOREM T1b == ASSUME NEW k \in Nat PROVE (\EE h : H(h, k)) => [](x = k)
<1>1. ASSUME NEW VARIABLE h PROVE H(h, k) => [](x = k)
  OMITTED
<1> QED BY <1>1, EEElim

(* A fact whose hypothesis is [](A /\ B), for the formula
   \EE h : []A /\ []B: a step with the hypotheses []A, []B. *)
LEMMA L2 == ASSUME NEW VARIABLE h PROVE [](h = x /\ h = 0) => [](x = 0)
<1>1. h = x /\ h = 0 => x = 0  OBVIOUS
<1> QED BY <1>1, PTL

THEOREM T2 == (\EE h : [](h = x) /\ [](h = 0)) => [](x = 0)
<1>1. ASSUME NEW VARIABLE h PROVE [](h = x) /\ [](h = 0) => [](x = 0)
  BY L2, PTL
<1> QED BY <1>1, EEElim

(* Two quantified formulas: one at a time. *)
F(h) == [](h = x)
G(k) == [](k = 0) /\ [](k = y)
THEOREM T3 == (\EE h : F(h)) /\ (\EE k : G(k)) => [](y = 0)
<1>1. ASSUME NEW VARIABLE h PROVE F(h) => ((\EE k : G(k)) => [](y = 0))
  <2>1. ASSUME NEW VARIABLE k PROVE F(h) /\ G(k) => [](y = 0)
    <3>1. k = 0 /\ k = y => y = 0  OBVIOUS
    <3> QED BY <3>1, PTL DEF G
  <2> QED BY <2>1, EEElim
<1> QED BY <1>1, EEElim

(* A clock with one more conjunct. *)
Clock(t) == (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t
Clock2(t) == Clock(t) /\ [](t \in BOOLEAN)
THEOREM T4 == \EE s : Clock2(s)
<1>1. \EE t : Clock(t)
  BY EEClock DEF Clock
<1>2. ASSUME NEW VARIABLE t PROVE Clock(t) => \EE s : Clock2(s)
  <2>1. Clock(t) => [](t \in BOOLEAN)
    <3>1. t = FALSE => t \in BOOLEAN  OBVIOUS
    <3>2. t \in BOOLEAN /\ [t' = ~t]_t => (t \in BOOLEAN)'  OBVIOUS
    <3> QED BY <3>1, <3>2, PTL DEF Clock
  <2>2. ASSUME Clock(t) PROVE \EE s : Clock2(s)
    <3>1. [](t \in BOOLEAN)  BY <2>1, <2>2
    <3> QED BY <2>2, <3>1, EEIntro
  <2> QED BY <2>2
<1> QED BY <1>1, <1>2, EEElim

(* The change of a tuple in EEHistory. *)
THEOREM T5 == \EE h : (h = 0) /\ [][<<x, y>>' # <<x, y>> /\ h' = h + 1]_<<h, x, y>>
BY EEHistory
====
stderr: All [0-9]+ obligations proved
