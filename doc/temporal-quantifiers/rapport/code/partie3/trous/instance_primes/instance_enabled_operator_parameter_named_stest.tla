---- MODULE instance_enabled_operator_parameter_named_stest ----
(* `Hd` binds what its argument mentions because of the operator that it passes
   to `Ap`. So the instance of Hd(v) is not I!Hd({y}).
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
En(u) == ENABLED (v' # u')
Ap(op(_), a) == op(a)
Hd(a) == Ap(En, a)
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, Ap, En
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!Ap, I!En
====
