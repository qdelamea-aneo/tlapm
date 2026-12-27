---- MODULE subexpression_instance_enabled_call_submodule_stest ----
(* D!1 is En(v), that is FALSE.  The instance substitutes nothing, because v is a
   variable of this module. *)
EXTENDS TLAPS
VARIABLE v
---- MODULE Inner ----
En(x) == ENABLED (v' # x')
D == <<En(v), 2>>
====
I == INSTANCE Inner
THEOREM I!D!1
  BY ExpandENABLED DEF I!En
====
sany-rejects: a part of a definition of an instance with a call
