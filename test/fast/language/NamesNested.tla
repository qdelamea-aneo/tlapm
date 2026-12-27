---- MODULE NamesNested ----
(* For names_submodule_extends_test. *)
EXTENDS NamesBase
---- MODULE V ----
EXTENDS NamesBase
K == INSTANCE NamesBase
G == <<K!R, 2>>
====
LOCAL K == INSTANCE V
====
