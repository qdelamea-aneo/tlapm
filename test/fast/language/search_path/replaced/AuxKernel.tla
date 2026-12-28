---- MODULE AuxKernel ----
(* Not the module of the library: the two statements are false. *)
EXTENDS Integers, TLAPS
Trace(v, c, t) == c = 0 /\ FALSE
Insert(v, k, s) == s = k /\ FALSE
THEOREM TraceExists == \AA v : \EE c, t : Trace(v, c, t)
THEOREM InsertExists == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
====
