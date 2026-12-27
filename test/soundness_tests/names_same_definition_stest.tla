---- MODULE names_same_definition_stest ----
(* The D of NamesTextInstance is the one of NamesText, so NamesTextBoth has no
   copy of it.  S needs it: in J!F, D is 1 and not the bound variable y. *)
EXTENDS NamesTextBoth, TLAPS
---- MODULE S ----
EXTENDS NamesTextInstance
====
J == INSTANCE S
THEOREM FALSE
<1>1. J!F
  BY DEF J!F
<1>2. ~J!F
  BY J!T
<1>. QED
  BY <1>1, <1>2
====
