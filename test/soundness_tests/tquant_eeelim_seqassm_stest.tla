---- MODULE tquant_eeelim_seqassm_stest ----
(* R1 attack "SeqAssm": as tquant_eeelim_assumed_sequent_stest, but the
   assumed sequent is first restated as step <1>1, so that the fact given
   to EEElim is a step and not an assumption.  The assumption is still in
   the context, and it is not invariant under stuttering.
   (The step <1>1 is the first assumption itself, hence valid; its proof
   is OMITTED because no backend uses an ASSUMED sequent that declares a
   variable for another variable, since nested sequents were repaired in
   the PTL backend.  The rule step must fail whatever the proof of <1>1.)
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
  OMITTED
<1> QED BY <1>1, EEElim
====
