---- MODULE AAElim_implication_refused_test ----
(* AAElim with a usable fact B => \AA x : F is refused when B is not
   available, although the theorems below are true.  Each theorem has
   exactly one obligation that must fail. *)
EXTENDS TLAPS
VARIABLES x, y, v

Spec == [](x = 0)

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

(* one of two antecedents is true, but nothing says so *)
LEMMA All2 == Spec => ([](y = y) => \AA b : [](b = b /\ x = 0))
BY AllP

THEOREM R4 == Spec => [](v = v /\ x = 0)
BY All2, AAElim
====
stderr: there is no usable fact of the form
stderr: 3/[0-9]+ obligations failed
