---- MODULE instance_time_test ----
(* Valid uses, with PTL, of theorems imported by INSTANCE whose
   assumptions are constant in the instantiated module.  The time of
   such an assumption ("always" or "now") is computed again in the
   instantiating module: an assumption that is still constant holds
   always, one that became a state predicate holds now. *)
EXTENDS TLAPS, Integers
CONSTANTS k, j
VARIABLES x, y

C == INSTANCE InstTimeRules WITH a <- k, b <- j
S == INSTANCE InstTimeRules WITH a <- x, b <- y
T == INSTANCE InstTimeTemporal WITH n <- k, v <- x

(* Constants for constants.  The nested hypothesis k = 1 of C!MP is
   constant, hence holds always if it holds now: this proof needs it. *)
THEOREM ASSUME ASSUME k = 1 PROVE j = 1 PROVE [](k = 1 => j = 1)
BY C!MP, PTL

THEOREM ASSUME k = 1, k = 1 => j = 1 PROVE [](j = 1)
BY C!Direct, PTL

(* State functions for constants.  S!Contra is
   ASSUME (ASSUME x = 1 PROVE y = 1) PROVE ~(y = 1) => ~(x = 1),
   an implication between formulas about the current state. *)
THEOREM [](x = 1 => y = 1) => [](~(y = 1) => ~(x = 1))
<1>1. SUFFICES ASSUME [](x = 1 => y = 1) PROVE [](~(y = 1) => ~(x = 1))
  OBVIOUS
<1>2. ASSUME x = 1 PROVE y = 1
  BY <1>1, <1>2, PTL
<1> QED BY <1>2, S!Contra, PTL

THEOREM ASSUME [](x = 1), [](x = 1 => y = 1) PROVE [](y = 1)
BY S!Direct, PTL

(* The hypothesis x \in Nat of S!AddZero is about the current state: the
   theorem can be used in each state. *)
THEOREM [](x \in Nat => x + 0 = x)
BY S!AddZero, PTL

(* A module with a variable: its constant is replaced by a constant. *)
THEOREM ASSUME k = 0, [](k = 0 => x = 0) PROVE [](x = 0)
BY T!Stable, PTL

THEOREM ASSUME k = 0, ASSUME k = 0 PROVE [](x = 0) PROVE [](x = 0)
BY T!Nested, PTL
====
stderr: All [0-9]+ obligations proved
