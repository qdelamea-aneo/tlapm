-------------------------- MODULE AuxKernel_proofs --------------------------
(* The two axioms.  Each pragma accepts the formula below and no other.      *)
EXTENDS AuxKernel

THEOREM TraceExists_proved == \AA v : \EE c, t : Trace(v, c, t)
BY EETrace

THEOREM InsertExists_proved == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
BY EEInsert
=============================================================================
