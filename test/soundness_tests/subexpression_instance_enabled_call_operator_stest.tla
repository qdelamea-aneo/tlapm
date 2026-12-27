---- MODULE subexpression_instance_enabled_call_operator_stest ----
(* Ap(En) is En(v), that is FALSE. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE v
En(x) == ENABLED (v' # x')
Ap(P(_)) == P(v)
D == <<Ap(En), 2>>
====
VARIABLE y
I == INSTANCE Inner WITH v <- <<y>>
THEOREM I!D!1
  BY ExpandENABLED DEF I!En, I!Ap
====
sany-rejects: a part of a definition of an instance with a call
