---- MODULE WrapMidOwn ----
(* Auxiliary module of the tests *wrapper*_stest.tla: it instantiates
   WrapInner, does not extend TLAPS, and defines operators of its own
   with the names that tlapm used for its internal form of ENABLED and
   \cdot.  These are ordinary operators; they have nothing to do with the
   ENABLED of WrapInner. *)
VARIABLE x
EnabledWrapper(Op(_)) == TRUE
CdotWrapper(Op(_)) == TRUE
I(q) == INSTANCE WrapInner
HStuck == \EE q : I(q)!FairStuck
====
