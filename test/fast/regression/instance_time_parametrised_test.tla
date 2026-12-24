---- MODULE instance_time_parametrised_test ----
(* Like instance_time_test, for a parametrised instance.  Nothing is
   known of the level of the arguments when the instance is made, so the
   assumptions of its theorems hold "now". *)
EXTENDS TLAPS, Integers
CONSTANTS k, j
VARIABLES x, y

P(u, w) == INSTANCE InstTimeRules WITH a <- u, b <- w

THEOREM [](x = 1 => y = 1) => [](~(y = 1) => ~(x = 1))
<1>1. SUFFICES ASSUME [](x = 1 => y = 1) PROVE [](~(y = 1) => ~(x = 1))
  OBVIOUS
<1>2. ASSUME x = 1 PROVE y = 1
  BY <1>1, <1>2, PTL
<1> QED BY <1>2, P(x, y)!Contra, PTL

THEOREM ASSUME [](k = 1), [](k = 1 => j = 1) PROVE [](j = 1)
BY P(k, j)!Direct, PTL

THEOREM [](x \in Nat => x + 0 = x)
BY P(x, y)!AddZero, PTL
====
\* With SANY, the arguments of P(x, y)!Contra are lost.
parser: tlapm
stderr: All [0-9]+ obligations proved
