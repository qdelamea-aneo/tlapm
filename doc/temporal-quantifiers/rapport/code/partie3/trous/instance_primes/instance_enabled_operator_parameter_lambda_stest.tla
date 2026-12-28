---- MODULE instance_enabled_operator_parameter_lambda_stest ----
(* As instance_enabled_operator_parameter_named_stest, with nested LAMBDAs.
   In M, D is FALSE (theorem L). *)
EXTENDS TLAPS

---- MODULE M ----
EXTENDS TLAPS
VARIABLE v
Ap(op(_), a) == op(a)
Hd(a) == Ap(LAMBDA u : Ap(LAMBDA t : ENABLED (v' # t'), u), a)
D == Hd(v)
THEOREM L == ~D
BY ExpandENABLED DEF D, Hd, Ap
====

VARIABLE y
I == INSTANCE M WITH v <- {y}

THEOREM Wrong == I!D
BY ExpandENABLED DEF I!D, I!Hd, I!Ap
====
