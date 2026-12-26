---- MODULE extends_submodule_name_stest ----
(* ScopeInstance instantiates the file ScopeInner, where P is TRUE, and not
   the submodule ScopeInner of ScopeSubmodule, where P is FALSE. *)
EXTENDS ScopeSubmodule, ScopeInstance
THEOREM FALSE
BY InnerP DEF I!P
====
