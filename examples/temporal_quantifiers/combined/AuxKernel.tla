------------------------------ MODULE AuxKernel ------------------------------
(* The two existence axioms for auxiliary variables.  Everything in the other  *)
(* Aux modules is proved from these two formulas and from the introduction and *)
(* elimination rules of \EE and \AA.  The two OMITTED proofs below are the     *)
(* only ones of the library.                                                   *)
EXTENDS Integers, TLAPS

(* TRACE.  h is the number of changes of v so far; t never changes and t[n] is *)
(* the value of v after its n-th change, so t gives the past and the future.   *)
Trace(v, h, t) == /\ h = 0
                  /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>>
                  /\ [](v = t[h])

THEOREM TraceExists == \AA v : \EE h, t : Trace(v, h, t)
PROOF OMITTED

(* INSERT.  Every state is followed by k copies of itself, k being evaluated   *)
(* in that state; s counts the copies that remain.  s never stops changing.    *)
Insert(v, k, s) == /\ s = k
                   /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                   /\ []<><<s = 0>>_s

THEOREM InsertExists == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
PROOF OMITTED
================================================================================
