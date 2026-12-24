---- MODULE WrapMidLocal ----
(* Auxiliary module of the tests *wrapper*_stest.tla: as WrapMidT, with
   a LOCAL instance. *)
EXTENDS TLAPS
VARIABLE x
LOCAL I(q) == INSTANCE WrapInner
H == \EE q : I(q)!Fair
HE == \EE q : I(q)!En
====
