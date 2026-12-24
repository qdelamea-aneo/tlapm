---- MODULE AAElim_implication_test ----
(* AAElim with a usable fact B => \AA x : F: the rule reads it as the
   fact \AA x : F when every conjunct of B is available (a usable fact, or
   an antecedent of the goal), as EEElim reads B => \EE x : F. *)
EXTENDS TLAPS
VARIABLES x, y, v

Spec == [](x = 0)
P(b) == [](b = b /\ x = 0)

LEMMA AllP == Spec => \AA b : P(b)
<1>1. ASSUME NEW VARIABLE b PROVE Spec => P(b)
  <2>1. x = 0 => b = b /\ x = 0  OBVIOUS
  <2> QED BY <2>1, PTL DEF Spec, P
<1> QED BY <1>1, AAIntro

(* the antecedent of the fact is an antecedent of the goal *)
THEOREM A1 == Spec => P(v)
BY AllP, AAElim

(* the antecedent of the fact is a usable assumption *)
THEOREM A2 == ASSUME Spec PROVE P(v)
BY AllP, AAElim

(* two antecedents, one after the other, given in the other order *)
LEMMA All2 == Spec => ([](y = 0) => \AA b : P(b))
BY AllP

THEOREM A3 == [](y = 0) /\ Spec => P(v)
BY All2, AAElim

(* an antecedent that is a conjunction; one conjunct is an antecedent of
   the goal, the other one a usable fact *)
LEMMA All3 == Spec /\ [](y = 0) => \AA b : P(b)
BY AllP

THEOREM A4 == ASSUME [](y = 0) PROVE Spec => P(v)
BY All3, AAElim

(* the antecedent of the fact is a step that is cited *)
THEOREM A5 == ASSUME [](x = 0) PROVE P(v)
<1>1. Spec  BY DEF Spec
<1> QED BY <1>1, AllP, AAElim

(* the variable of the instance may occur in the antecedent of the fact:
   only \AA b : [](b = b) is instantiated *)
THEOREM A6 == ASSUME [](v = 0) => \AA b : [](b = b) PROVE [](v = 0) => [](v = v)
BY AAElim

(* the implication is itself an antecedent of the goal *)
THEOREM A7 == (Spec => \AA b : P(b)) /\ Spec => P(v)
BY AAElim

(* the instance is an implication *)
LEMMA All5 == Spec => \AA b : [](b = 0) => [](b # 1)
<1>1. ASSUME NEW VARIABLE b, [](b = 0) PROVE [](b # 1)
  <2>1. b = 0 => b # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1>2. \AA b : [](b = 0) => [](b # 1)  BY <1>1, AAIntro
<1> QED BY <1>2

THEOREM A8 == Spec => ([](v = 0) => [](v # 1))
BY All5, AAElim

(* the antecedent is the state predicate of the current scope *)
THEOREM A9 == ASSUME x = 0, x = 0 => \AA b : [](b = b) PROVE [](y = y)
BY AAElim
====
stderr: All [0-9]+ obligations proved
