---- MODULE EEIntro_refused_test ----
(* Uses of EEIntro that are refused although the theorems are true.  Each
   theorem below has exactly one obligation that must fail. *)
EXTENDS TLAPS
VARIABLES x, y

(* there is no equation for the variable *)
THEOREM R2 == \EE h : [](h = h)
<1>1. ASSUME NEW VARIABLE h PROVE [](h = h)
  OMITTED
<1> QED BY <1>1, EEIntro

(* the only candidate for the witness depends on a bound identifier *)
THEOREM R3 == ASSUME \A c \in {0} : [](c = 0) PROVE \EE h : [](h = 0)
BY EEIntro

(* the fact F(v) is not usable (hidden assumption of the named step) *)
THEOREM R4 == \EE h : [](h = y) => [](h = y)
<1>1. ASSUME [](x = y) PROVE \EE h : [](h = y)
  BY EEIntro
<1> QED OMITTED

(* the fact is an assumption, not a proved step *)
THEOREM R5 == ASSUME ASSUME NEW VARIABLE h, [](h = x) PROVE [](h = x)
              PROVE  \EE h : [](h = x)
BY EEIntro

(* an assumption of the context contains a temporal quantifier whose body
   is an action *)
THEOREM R6 == ASSUME \EE q : y' = y PROVE \EE h : [](h = x)
<1>1. ASSUME NEW VARIABLE h, [](h = x) PROVE [](h = x)
  OMITTED
<1> QED BY <1>1, EEIntro
====
stderr: 5/[0-9]+ obligations failed
