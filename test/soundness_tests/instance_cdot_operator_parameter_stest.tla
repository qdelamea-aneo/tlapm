---- MODULE instance_cdot_operator_parameter_stest ----
(* As instance_enabled_operator_parameter_named_stest, for \cdot.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Cd(u) == (v' # u') \cdot TRUE
Ap(op(_), a) == op(a)
Hd(a) == Ap(Cd, a)
D == Hd(v)
THEOREM L == ~D
BY ExpandCdot DEF D, Hd, Ap, Cd
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandCdot DEF I!D, I!Hd, I!Ap, I!Cd
====
