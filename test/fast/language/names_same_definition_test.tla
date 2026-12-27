---- MODULE names_same_definition_test ----
(* As names_same_definition_stest: what F and T are in J and in L. *)
EXTENDS NamesTextBoth, TLAPS
---- MODULE S ----
EXTENDS NamesTextInstance
THEOREM ~F
  BY T
====
J == INSTANCE S
THEOREM ~J!F
  BY DEF J!F
THEOREM ~J!F
  BY J!T
---- MODULE U ----
EXTENDS S, NamesText
G == F
====
L == INSTANCE U
THEOREM L!G <=> J!F
  BY DEF L!G, L!F, J!F
====
nostderr: status:failed
