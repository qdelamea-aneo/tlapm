---- MODULE ENABLEDrules_context_test ----
(* Contexts in which ENABLEDrules can be used: no assumption is about the
   next state. *)
EXTENDS Naturals
T == INSTANCE TLAPS
VARIABLES x, y
CONSTANT S

A == x' = 0 /\ y' \in S
B == x' = 0

(* through an instance, without assumptions *)
THEOREM ENABLED A => ENABLED B
<1>1. A => B
  BY DEF A, B
<1> QED BY <1>1, T!ENABLEDrules

(* assumptions about the current state, with SUFFICES and unnamed steps *)
THEOREM ASSUME x = 1, NEW c \in S, y \in S
        PROVE  ENABLED (x' = x + c /\ x = 1) => ENABLED (x' = 1 + c)
<1> SUFFICES ASSUME x = 1
             PROVE  ENABLED (x' = x + c /\ x = 1) => ENABLED (x' = 1 + c)
  OBVIOUS
<1> (x' = x + c /\ x = 1) => (x' = 1 + c)
  <2> QED OBVIOUS
<1> QED BY T!ENABLEDrules

(* an assumption about the next state in another branch of the proof *)
THEOREM ENABLED A <=> ENABLED (y' \in S /\ x' = 0)
<1>1. ASSUME x' = 1 PROVE x' # 0
  BY <1>1
<1>2. A <=> (y' \in S /\ x' = 0)
  BY DEF A
<1> QED BY <1>2, T!ENABLEDrules
====
