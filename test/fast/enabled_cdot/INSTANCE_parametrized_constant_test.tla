---- MODULE INSTANCE_parametrized_constant_test ----
(* A parametrized instance that substitutes its parameter for a constant
   which the module primes inside ENABLED, or evaluates in the intermediate
   state of \cdot.  For a constant argument the definitions are the plain
   substitution instances. *)
EXTENDS TLAPS, Naturals

---- MODULE Inner ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
D == ENABLED (c' # c)
P(u) == u'
D1 == ENABLED (P(c) # c)
D2 == (x' # x) \cdot (x = c /\ x' = x)
D3 == ENABLED (x' = c' + 1)
K == c
D4 == ENABLED (x' = K' /\ x' # K)
D5 == ENABLED (UNCHANGED <<x, c>>)
====

VARIABLE x
I(a) == INSTANCE Inner WITH c <- a

THEOREM ASSUME NEW k PROVE ~I(k)!D
BY ExpandENABLED DEF I!D
THEOREM ASSUME NEW k PROVE ~I(k)!D1
BY ExpandENABLED DEF I!D1
THEOREM ASSUME NEW k PROVE I(k)!D2 <=> (x' # x /\ x' = k)
BY ExpandCdot DEF I!D2
THEOREM ASSUME NEW k PROVE I(k)!D3
BY ExpandENABLED DEF I!D3
THEOREM I(5)!D3
BY ExpandENABLED DEF I!D3
THEOREM ASSUME NEW k PROVE ~I(k)!D4
BY ExpandENABLED DEF I!D4, I!K
THEOREM ASSUME NEW k PROVE I(k)!D5
BY ExpandENABLED DEF I!D5
====
