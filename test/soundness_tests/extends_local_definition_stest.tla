---- MODULE extends_local_definition_stest ----
(* The definition P of ScopeLocal is LOCAL.  The theorem of ScopeUser is
   about the P of ScopeBase, which is TRUE.  Its text used to be resolved
   again in this module, where the last P was the one of ScopeLocal. *)
EXTENDS ScopeBase, ScopeLocal, ScopeUser
THEOREM FALSE
BY UserP DEF P
====
