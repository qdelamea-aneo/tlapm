---- MODULE WrapMid ----
(* Auxiliary module of the tests *wrapper*_stest.tla: it instantiates
   WrapInner and does not extend TLAPS. *)
VARIABLE x
I(q) == INSTANCE WrapInner
H == \EE q : I(q)!Fair
====
