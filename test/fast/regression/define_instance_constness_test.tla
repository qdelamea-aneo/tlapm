---- MODULE define_instance_constness_test ----
(* Definitions made by an INSTANCE in a DEFINE step: a definition whose
   body is constant after the substitution of the instance holds always
   if it holds now. *)
EXTENDS TLAPS, Integers
CONSTANTS k, j
VARIABLES x, y

\* An INSTANCE in a proof does not load the module.
J0 == INSTANCE InstTimeRules WITH a <- 1, b <- 1

THEOREM k = 1 => [](k = 1)
<1> DEFINE I == INSTANCE InstTimeRules WITH a <- k, b <- j
<1>1. ASSUME I!P PROVE []I!P
  BY <1>1, PTL
<1> QED BY <1>1 DEF I!P

THEOREM j = 1 => [](j = 1)
<1> DEFINE I(u) == INSTANCE InstTimeRules WITH a <- u, b <- j
<1>1. ASSUME I(k)!Q(1) PROVE []I(k)!Q(1)
  BY <1>1, PTL
<1> QED BY <1>1 DEF I!Q

(* x = 1 holds now: nothing is lost for a proof about the current state *)
THEOREM x = 1 => x + 0 = 1
<1> DEFINE I == INSTANCE InstTimeRules WITH a <- x, b <- y
<1>1. ASSUME I!P PROVE x + 0 = 1
  BY <1>1 DEF I!P
<1> QED BY <1>1 DEF I!P
====
\* With SANY, tlapm does not support INSTANCE in a DEFINE step.
parser: tlapm
stderr: All [0-9]+ obligations proved
