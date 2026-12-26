---- MODULE EEElim_refused_test ----
(* Uses of EEElim that are refused although the theorems are true: the
   accepted shapes are deliberately few.  Each theorem below has exactly
   one obligation, which must fail. *)
EXTENDS TLAPS
VARIABLES x, y

H(h) == [](h = x) /\ [](h = 0)
G == [](x = 0)
LEMMA L == ASSUME NEW VARIABLE h PROVE H(h) => G
  OMITTED

(* the \EE formula is not a usable fact: it is a hidden assumption *)
THEOREM R1 == ASSUME \EE h : H(h) PROVE G
<1>1. G  BY ONLY L, EEElim
<1> QED BY ONLY <1>1

(* the fact declares its variables in another order than the quantifier *)
THEOREM R2 == (\EE a, b : [](a = 0) /\ [](b = 1)) => [](x = x)
<1>1. ASSUME NEW VARIABLE b, NEW VARIABLE a, [](a = 0), [](b = 1) PROVE [](x = x)
  OMITTED
<1> QED BY <1>1, EEElim

(* the fact declares a constant *)
THEOREM R3 == (\EE h : H(h)) => G
<1>1. ASSUME NEW VARIABLE h, NEW c, H(h) PROVE G
  OMITTED
<1> QED BY <1>1, EEElim

(* the fact declares a constant before its variable (a lemma with a
   constant parameter must be restated as a step for that constant) *)
THEOREM R6 == (\EE h : H(h)) => G
<1>1. ASSUME NEW c, NEW VARIABLE h, H(h) PROVE G
  OMITTED
<1> QED BY <1>1, EEElim

(* the fact has a hypothesis in front of its variable that is not a usable
   fact (y = y is true, but nothing says so) *)
THEOREM R7 == (\EE h : H(h)) => G
<1>1. ASSUME y = y, NEW VARIABLE h, H(h) PROVE G
  OMITTED
<1> QED BY <1>1, EEElim

(* a rule pragma never hands the obligation over to a backend, even if a
   backend could prove it *)
THEOREM R4 == x = x
BY EEElim

(* the pragma cannot be combined with a backend *)
THEOREM R5 == (\EE h : H(h)) => G
BY L, EEElim, PTL
====
stderr: 7/[0-9]+ obligations failed
