---- MODULE EEIntro_implication_test ----
(* First form of EEIntro (witness variable) with a usable fact that is an
   implication: A => F(v) proves the goal A => \EE h : F(h), because the
   antecedents of the goal are assumed of the current behavior.  More
   generally the conclusion of a usable implication is usable when its
   antecedents are usable facts or antecedents of the goal. *)
EXTENDS TLAPS
VARIABLES x, v
F(h) == [](h = x) /\ [][h' = x']_<<h, x>>
A == [](v = x)
B == [](x = x)

LEMMA Step == v = x /\ (v = x)' => [v' = x']_<<v, x>>
OBVIOUS

THEOREM T1 == A => \EE h : F(h)
<1>1. A => F(v)  BY Step, PTL DEF A, F
<1> QED BY <1>1, EEIntro

(* the antecedents in another form: nested, and in another order *)
THEOREM T2 == B /\ A => \EE h : F(h)
<1>1. A => (B => F(v))  BY Step, PTL DEF A, F
<1> QED BY <1>1, EEIntro

THEOREM T3 == B => (A => \EE h : F(h))
<1>1. A /\ B => F(v)  BY Step, PTL DEF A, F
<1> QED BY <1>1, EEIntro

(* an antecedent of the fact that is a usable fact *)
LEMMA Refl == x = x
OBVIOUS

THEOREM T4 == A => \EE h : F(h)
<1>1. B  BY Refl, PTL DEF B
<1>2. A /\ B => F(v)  BY Step, PTL DEF A, F
<1> QED BY <1>1, <1>2, EEIntro

(* a chain of implications *)
THEOREM T5 == A => \EE h : F(h)
<1>1. A => B  BY Refl, PTL DEF B
<1>2. B => (A => F(v))  BY Step, PTL DEF A, F
<1> QED BY <1>1, <1>2, EEIntro
====
stderr: All [0-9]+ obligations proved
