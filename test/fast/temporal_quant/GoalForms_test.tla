---- MODULE GoalForms_test ----
(* Goals and facts that are nested implications or negations:
   A => (B => C) is read as A /\ B => C, and ~F as F => FALSE. *)
EXTENDS Naturals, TLAPS
VARIABLES y, z

H(h) == [](h = y)

(* a nested implication, with the quantified formula as second antecedent *)
LEMMA S1 == ASSUME NEW VARIABLE h PROVE [](y = 0) => (H(h) => [](h = 0))
<1>1. h = y /\ y = 0 => h = 0  OBVIOUS
<1> QED BY <1>1, PTL DEF H

LEMMA S1b == ASSUME NEW VARIABLE h PROVE [](y = 0) => (H(h) => [](y = 0))
BY PTL

THEOREM Curried == [](y = 0) => ((\EE h : H(h)) => [](y = 0))
BY S1b, EEElim

(* the same fact for the goal written with a conjunction, and conversely *)
THEOREM Uncurried == [](y = 0) /\ (\EE h : H(h)) => [](y = 0)
BY S1b, EEElim

LEMMA S1c == ASSUME NEW VARIABLE h PROVE [](y = 0) /\ H(h) => [](y = 0)
BY PTL

THEOREM Curried2 == [](y = 0) => ((\EE h : H(h)) => [](y = 0))
BY S1c, EEElim

(* three antecedents, the conclusion an implication *)
THEOREM Curried3 == [](z = 0) => ((\EE h : H(h)) => ([](y = 0) => [](y = 0)))
BY S1b, EEElim

(* a negation *)
LEMMA S2 == ASSUME NEW VARIABLE h PROVE ~(H(h) /\ h # y)
<1>1. h = y => ~(h # y)  OBVIOUS
<1> QED BY <1>1, PTL DEF H

THEOREM Negated == ~(\EE h : H(h) /\ h # y)
BY S2, EEElim

THEOREM Negated2 == (\EE h : H(h) /\ h # y) => FALSE
BY S2, EEElim

LEMMA S3 == ASSUME NEW VARIABLE h, H(h), h # y PROVE FALSE
BY S2, PTL

THEOREM Negated3 == ~(\EE h : H(h) /\ h # y)
BY S3, EEElim

(* a negation under an antecedent *)
THEOREM Negated4 == [](z = 0) => ~(\EE h : H(h) /\ h # y)
BY S2, EEElim

(* a usable fact B1 => (B2 => \EE x : F) with B1 and B2 usable *)
THEOREM Fact == ASSUME [](y = 0), [](z = 0),
                       [](z = 0) => ([](y = 0) => \EE h : H(h))
                PROVE  [](y = 0)
BY S1b, EEElim

(* AAIntro: the body is a negation, or a nested implication *)
THEOREM AllNot == \AA h : ~(H(h) /\ h # y)
BY S2, AAIntro

THEOREM AllCurried == \AA h : [](y = 0) => (H(h) => [](h = 0))
BY S1, AAIntro

(* EEIntro with a state function as witness: the body is a negation *)
THEOREM ExNot == \EE h : ~(H(h) /\ h # y)
<1>1. ASSUME NEW VARIABLE h, [](h = y) PROVE ~(H(h) /\ h # y)
  BY S2, PTL
<1> QED BY <1>1, EEIntro

(* AAElim: the instance is a negation, or an implication, also under an
   antecedent of the goal *)
THEOREM InstNot == ASSUME NEW VARIABLE v, \AA h : ~(H(h) /\ h # y)
                   PROVE  ~(H(v) /\ v # y)
BY AAElim

THEOREM InstNot2 == ASSUME NEW VARIABLE v, \AA h : ~(H(h) /\ h # y)
                    PROVE  [](z = 0) => ~(H(v) /\ v # y)
BY AAElim

THEOREM InstImp == ASSUME NEW VARIABLE v, \AA h : [](y = 0) => (H(h) => [](h = 0))
                   PROVE  [](y = 0) => (H(v) => [](v = 0))
BY AAElim

THEOREM InstImp2 == ASSUME NEW VARIABLE v
                    PROVE  [](z = 0) => ((\AA h : H(h) => [](h = y)) => (H(v) => [](v = y)))
BY AAElim
====
stderr: All [0-9]+ obligations proved
