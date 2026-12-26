---- MODULE submodule_extends_again_stest ----
(* The submodule and the module that contains it extend ScopeBase: there is
   one variable x, and D is x. *)
EXTENDS ScopeBase, TLAPS
D == x
---- MODULE Inner ----
EXTENDS ScopeBase
THEOREM ENABLED (x' = 1 /\ D' = 2)
BY ExpandENABLED DEF D
====
====
