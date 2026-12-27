---- MODULE subexpression_instance_enabled_call_stest ----
(* D!1 is En(v), that is FALSE: ENABLED (v' # v').  Its instance is FALSE too, but
   I!En(<<y>>) is TRUE. *)
EXTENDS TLAPS
---- MODULE Inner ----
VARIABLE v
En(x) == ENABLED (v' # x')
D == <<En(v), 2>>
====
VARIABLE y
I == INSTANCE Inner WITH v <- <<y>>
THEOREM I!D!1
  BY ExpandENABLED DEF I!En
====
sany-rejects: a part of a definition of an instance with a call
