---- MODULE AAElim_implication_refused_test ----
(* AAElim with a usable fact B => \AA x : F is refused when B is not
   available, although the theorems below are true.  Each theorem has
   exactly one obligation that must fail. *)
EXTENDS TLAPS
VARIABLES x, y, v

Spec == [](x = 0)
Inv == [](x = 0 /\ x = x)

LEMMA AllP == Spec => \AA b : [](b = b /\ x = 0)
<1>1. ASSUME NEW VARIABLE b PROVE Spec => [](b = b /\ x = 0)
  <2>1. x = 0 => b = b /\ x = 0  OBVIOUS
  <2> QED BY <2>1, PTL DEF Spec
<1> QED BY <1>1, AAIntro

(* the antecedent Spec is an assumption, but it is not usable *)
THEOREM R1 == ASSUME Spec PROVE [](v = v /\ x = 0)
<1>1. [](v = v /\ x = 0)  BY ONLY AllP, AAElim
<1> QED BY ONLY <1>1

(* the antecedent Spec is a step that is not cited *)
THEOREM R2 == ASSUME [](x = 0) PROVE [](v = v /\ x = 0)
<1>1. Spec  BY DEF Spec
<1>2. [](v = v /\ x = 0)  BY ONLY AllP, AAElim
<1> QED BY ONLY <1>2

(* the antecedent is the conclusion of another usable implication: the
   rule does not chain implications.  Way around: prove Spec as a step and
   cite it, or prove (\AA b : ...) => instance with AAElim and conclude
   with PTL. *)
LEMMA AllI == Inv => \AA b : [](b = b /\ x = 0)
<1>1. ASSUME NEW VARIABLE b PROVE Inv => [](b = b /\ x = 0)
  <2>1. x = 0 /\ x = x => b = b /\ x = 0  OBVIOUS
  <2> QED BY <2>1, PTL DEF Inv
<1> QED BY <1>1, AAIntro

LEMMA SpecInv == Spec => Inv
<1>1. x = 0 => x = 0 /\ x = x  OBVIOUS
<1> QED BY <1>1, PTL DEF Spec, Inv

THEOREM R3 == Spec => [](v = v /\ x = 0)
BY AllI, SpecInv, AAElim

(* one of two antecedents is true, but nothing says so *)
LEMMA All2 == Spec => ([](y = y) => \AA b : [](b = b /\ x = 0))
BY AllP

THEOREM R4 == Spec => [](v = v /\ x = 0)
BY All2, AAElim

(* the way around of R3 *)
THEOREM W3 == Spec => [](v = v /\ x = 0)
<1>1. (\AA b : [](b = b /\ x = 0)) => [](v = v /\ x = 0)  BY AAElim
<1> QED BY <1>1, AllI, SpecInv, PTL
====
stderr: there is no usable fact of the form
stderr: 4/[0-9]+ obligations failed
