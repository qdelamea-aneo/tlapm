---- MODULE ENABLEDrules_refused_test ----
(* Contexts in which ENABLEDrules cannot be used, because an assumption is
   about the next state. In each theorem, the step that uses the pragma is
   refused, for this reason, and the other steps are proved. *)
EXTENDS TLAPS
VARIABLE x

A(c) == x' # c
B == FALSE

(* the domain of a constant *)
THEOREM ASSUME NEW c \in {x'} PROVE ENABLED A(c) => ENABLED B
<1>1. A(c) => B
  BY DEF A
<1> QED BY <1>1, ENABLEDrules

(* TAKE *)
THEOREM \A c \in {x'} : ENABLED A(c) => ENABLED B
<1> TAKE c \in {x'}
<1>1. A(c) => B
  BY DEF A
<1> QED BY <1>1, ENABLEDrules

(* a hidden assumption, with SUFFICES and unnamed steps *)
THEOREM ASSUME NEW c, x' = c PROVE ENABLED A(c) => ENABLED B
<1>0. SUFFICES ASSUME TRUE PROVE ENABLED A(c) => ENABLED B
  OBVIOUS
<1>1. A(c) => B
  <2> x' = c
    OBVIOUS
  <2> QED BY DEF A
<1> USE ONLY TRUE
<1> QED BY <1>1, ENABLEDrules

(* PICK, CASE and HAVE *)
THEOREM TRUE => \E c : ENABLED A(c) => ENABLED B
<1> HAVE TRUE
<1>1. PICK c : c = x'
  OBVIOUS
<1>2. A(c) => B
  BY <1>1 DEF A
<1>3. ENABLED A(c) => ENABLED B
  BY <1>2, ENABLEDrules
<1> QED BY <1>3

THEOREM x' = 0 => (ENABLED A(0) <=> ENABLED B)
<1>1. CASE x' = 0
  <2>1. A(0) <=> B
    BY <1>1 DEF A, B
  <2> QED BY <2>1, ENABLEDrules
<1> QED BY <1>1
====
stderr: ENABLEDrules cannot be used in this step
stderr: 5/34 obligations failed
