---- MODULE subexpression_instance_enabled_call_argument_stest ----
(* Ap(En, v) is En(v), that is FALSE. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE v
En(x) == ENABLED (v' # x')
Ap(P(_), x) == P(x)
D == <<Ap(En, v), 2>>
====
VARIABLE y
I == INSTANCE Inner WITH v <- <<y>>
THEOREM I!D!1
  BY ExpandENABLED DEF I!En, I!Ap
====
sany-rejects: a part of a definition of an instance with a call
