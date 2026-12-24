---- MODULE NestedMidPlain ----
(* Auxiliary module of NestedInstance_test: as NestedMid, without
   EXTENDS TLAPS and without proofs. *)
VARIABLE x
I(q) == INSTANCE NestedInner
H == \EE q : I(q)!Fair
====
