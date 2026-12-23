---- MODULE tquant_eeelim_seqassm_stest ----
(* R1 attack "SeqAssm": as tquant_eeelim_assumed_sequent_stest, but the
   assumed sequent is first re-derived as step <1>1, so that the fact given
   to EEElim is a proved step.  The assumption is still in the context, and
   it is not invariant under stuttering.
   The theorem is false: on a behavior whose first step changes y, no
   variant of the same length satisfies B(x), so the first assumption
   holds; \EE x : B(x) holds (insert a step that sets x to 1 first). *)
EXTENDS TLAPS
VARIABLE y
B(x) == (x = 0) /\ [][ x' = 1 /\ (x = 0 => y' = y) ]_<<x,y>>

THEOREM ASSUME ASSUME NEW VARIABLE x, B(x) PROVE FALSE,
               \EE x : B(x)
        PROVE  FALSE
<1>1. ASSUME NEW VARIABLE x, B(x) PROVE FALSE
  BY <1>1, PTL
<1> QED BY <1>1, EEElim
====
