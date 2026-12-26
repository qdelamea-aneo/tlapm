---- MODULE AA_refused_test ----
(* Uses of AAIntro and AAElim that are refused although the theorems are
   true.  Each theorem below has exactly one obligation that must fail. *)
EXTENDS TLAPS
VARIABLES x, y

(* AAElim with an action instead of a state function (SANY accepts x' in
   the goal, which is an action; the instance would be one too) *)
THEOREM R1 == ASSUME \AA a : a = a PROVE x' = x'
BY AAElim

(* AAElim: the \AA formula is hidden *)
THEOREM R2 == ASSUME \AA a : [](a = a) PROVE [](x = x)
<1>1. [](x = x)  BY ONLY AAElim
<1> QED BY ONLY <1>1

(* AAIntro: the fact is given for a constant *)
THEOREM R3 == \AA a : [](a = a)
<1>1. ASSUME NEW a PROVE [](a = a)
  OMITTED
<1> QED BY <1>1, AAIntro
====
stderr: 3/[0-9]+ obligations failed
