---- MODULE INSTANCE_operator_parameter_test ----
(* A parameter of an operator of an instantiated module, in the scope of
   ENABLED or \cdot.  The instantiated operator has the meaning of the
   operator for every argument: ENABLED binds the primed variables of an
   action-level argument, and of a state-level argument that the operator
   primes; \cdot evaluates an argument of its second argument in the
   intermediate state.  For a constant argument all of this is the plain
   substitution. *)
EXTENDS TLAPS

---- MODULE Inner ----
EXTENDS TLAPS
VARIABLES x, w
S(u) == u
\* the parameter under a prime: D(p) is ENABLED (x' = 0 /\ p' = 1)
D(p) == ENABLED (x' = 0 /\ S(p)' = 1)
\* the parameter in the current state
A(p) == ENABLED (x' = 0 /\ S(p) = 1)
B(p) == ENABLED (x' = p)
\* the parameter in the intermediate state of \cdot
C(p) == (x' = 0) \cdot (x' = x /\ S(p) = 1)
Fair(i) == WF_x(x' = i)
En(i) == ENABLED <<x' = i>>_x
\* applications inside the module: they are instances of the formulas
DW == D(w)
DX == D(x)
AX == A(x')
THEOREM TW == DW
BY ExpandENABLED DEF DW, D, S
THEOREM TX == ~DX
BY ExpandENABLED DEF DX, D, S
THEOREM TA == ~AX
BY ExpandENABLED DEF AX, A, S
====

VARIABLES y, z
I == INSTANCE Inner WITH x <- y, w <- z

\* constant arguments
THEOREM I!D(1)
BY ExpandENABLED DEF I!D, I!S
THEOREM ASSUME NEW k PROVE I!D(k) <=> (k = 1)
BY ExpandENABLED DEF I!D, I!S
THEOREM ASSUME NEW k PROVE I!A(k) <=> (k = 1)
BY ExpandENABLED DEF I!A, I!S
THEOREM ASSUME NEW k PROVE I!B(k)
BY ExpandENABLED DEF I!B
THEOREM ASSUME NEW k PROVE I!C(k) <=> (y' = 0 /\ k = 1)
BY ExpandCdot DEF I!C, I!S
THEOREM ASSUME NEW k PROVE I!En(k) <=> (k # y)
BY ExpandENABLED DEF I!En
THEOREM ASSUME NEW k PROVE I!Fair(k) <=> (<>[]I!En(k) => []<><<y' = k>>_y)
BY DEF I!Fair, I!En

\* state-level arguments
THEOREM I!D(z)
BY ExpandENABLED DEF I!D, I!S
THEOREM I!A(z) <=> (z = 1)
BY ExpandENABLED DEF I!A, I!S
THEOREM I!B(z)
BY ExpandENABLED DEF I!B
THEOREM I!C(z) <=> (y' = 0)
BY ExpandCdot DEF I!C, I!S
THEOREM I!En(z) <=> (z # y)
BY ExpandENABLED DEF I!En

\* an action-level argument
THEOREM I!A(z')
BY ExpandENABLED DEF I!A, I!S

\* the applications inside the module, and its theorems
THEOREM I!DW /\ ~I!DX /\ ~I!AX
BY I!TW, I!TX, I!TA
THEOREM I!DW
BY ExpandENABLED DEF I!DW
THEOREM ~I!DX
BY ExpandENABLED DEF I!DX
THEOREM ~I!AX
BY ExpandENABLED DEF I!AX
====
