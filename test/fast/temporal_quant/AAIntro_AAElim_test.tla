---- MODULE AAIntro_AAElim_test ----
(* The rules AAIntro and AAElim: accepted shapes. *)
EXTENDS TLAPS
VARIABLES x, y

(**** AAIntro ****)

THEOREM A1 == \AA a : [](a = a)
<1>1. ASSUME NEW VARIABLE a PROVE [](a = a)
  <2>1. a = a  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, AAIntro

(* the goal has an antecedent, which is a side hypothesis of the fact *)
THEOREM A2 == [](x = 0) => \AA a : [](a = a /\ x = 0)
<1>1. ASSUME NEW VARIABLE a PROVE [](x = 0) => [](a = a /\ x = 0)
  <2>1. x = 0 => a = a /\ x = 0  OBVIOUS
  <2> QED BY <2>1, PTL
<1> QED BY <1>1, AAIntro

(* the body is an implication; its antecedent is a hypothesis of the fact *)
THEOREM A3 == \AA a : [](a = 0) => [](a # 1)
<1>1. ASSUME NEW VARIABLE a, [](a = 0) PROVE [](a # 1)
  <2>1. a = 0 => a # 1  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL
<1> QED BY <1>1, AAIntro

(* a theorem as the fact; two variables *)
LEMMA L == ASSUME NEW VARIABLE a, NEW VARIABLE b PROVE [](a = b) => [](b = a)
<1>1. a = b => b = a  OBVIOUS
<1> QED BY <1>1, PTL

THEOREM A4 == \AA p, q : [](p = q) => [](q = p)
BY L, AAIntro

(**** AAElim ****)

(* the \AA formula is an assumption *)
THEOREM B1 == ASSUME \AA a : [](a = a) PROVE [](x = x)
BY AAElim

(* the \AA formula is a proved step; two variables; the instance is an
   implication *)
THEOREM B2 == [](x = y) => [](y = x)
<1>1. \AA p, q : [](p = q) => [](q = p)  BY A4, PTL
<1> QED BY <1>1, AAElim

(* the \AA formula is the antecedent of the goal *)
THEOREM B3 == (\AA a : [](a = a)) => [](y = y)
BY AAElim
====
stderr: All [0-9]+ obligations proved
