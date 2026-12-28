---- MODULE instance_enabled_operator_parameter_let_stest ----
(* As instance_enabled_operator_parameter_named_stest, with an operator of a LET
   that applies its parameter to the argument of the definition.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
En(u) == ENABLED (v' # u')
Hd(a) == LET H(q(_)) == q(a) IN H(En)
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, En
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!En
====
