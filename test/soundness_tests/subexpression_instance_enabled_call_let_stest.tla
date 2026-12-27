---- MODULE subexpression_instance_enabled_call_let_stest ----
(* K(v) is En(v), that is FALSE. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE v
En(x) == ENABLED (v' # x')
D == LET K(z) == En(z) IN <<K(v), 2>>
====
VARIABLE y
I == INSTANCE Inner WITH v <- <<y>>
THEOREM I!D!1!1
  BY ExpandENABLED DEF I!En
====
sany-rejects: a part of a definition of an instance with a call
