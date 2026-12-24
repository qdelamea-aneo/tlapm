---- MODULE INSTANCE_parametrized_constant_state_test ----
(* As INSTANCE_parametrized_constant_test, with a variable as the argument
   of the instance.  SANY rejects this (the argument must be a constant,
   because Inner is not a constant module).  The TLAPM parser accepts it,
   and the definitions mean the formulas obtained by substitution:
   I(x)!D is ENABLED (x' # x), and I(x)!D2 is
   (x' # x) \cdot (x = x /\ x' = x), that is x' # x. *)
EXTENDS TLAPS, Naturals

---- MODULE Inner ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
D == ENABLED (c' # c)
P(u) == u'
D1 == ENABLED (P(c) # c)
D2 == (x' # x) \cdot (x = c /\ x' = x)
K == c
D4 == ENABLED (x' = K' /\ x' # K)
====

VARIABLE x
I(a) == INSTANCE Inner WITH c <- a

THEOREM I(x)!D
BY ExpandENABLED DEF I!D
THEOREM I(x)!D1
BY ExpandENABLED DEF I!D1
THEOREM I(x)!D2 <=> (x' # x)
BY ExpandCdot DEF I!D2
THEOREM I(x)!D4
BY ExpandENABLED DEF I!D4, I!K
====
parser: tlapm
