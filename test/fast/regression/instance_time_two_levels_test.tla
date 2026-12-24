---- MODULE instance_time_two_levels_test ----
(* Like instance_time_test, through two levels of INSTANCE, and for a
   module that extends the instantiating module. *)
EXTENDS TLAPS, Integers
CONSTANTS k, j
VARIABLES x, y

C == INSTANCE InstTimeRulesMid WITH e <- k, f <- j
S == INSTANCE InstTimeRulesMid WITH e <- x, f <- y

(* constants: the nested hypothesis k = 1 holds always *)
THEOREM ASSUME ASSUME k = 1 PROVE j = 1 PROVE [](k = 1 => j = 1)
BY C!R!MP, PTL

THEOREM ASSUME ASSUME k = 1 PROVE j = 1 PROVE [](k = 1 => j = 1)
BY C!Own, PTL

(* state functions: the theorems are about the current state *)
THEOREM [](x = 1 => y = 1) => [](~(y = 1) => ~(x = 1))
<1>1. SUFFICES ASSUME [](x = 1 => y = 1) PROVE [](~(y = 1) => ~(x = 1))
  OBVIOUS
<1>2. ASSUME x = 1 PROVE y = 1
  BY <1>1, <1>2, PTL
<1> QED BY <1>2, S!R!Contra, PTL

THEOREM [](x \in Nat => x + 0 = x)
BY S!R!AddZero, PTL
====
stderr: All [0-9]+ obligations proved
