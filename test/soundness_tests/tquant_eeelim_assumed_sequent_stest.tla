---- MODULE tquant_eeelim_assumed_sequent_stest ----
(* The sequent used by EEElim is an ASSUMPTION of the theorem.  As an
   assumption it only speaks about the variants of the current behavior
   that have the same length.
   The theorem is false: on a behavior whose first step changes y, no
   variant of the same length satisfies B(x), so the first assumption
   holds; \EE x : B(x) holds (insert a step that sets x to 1 first). *)
EXTENDS TLAPS
VARIABLE y
B(x) == (x = 0) /\ [][ x' = 1 /\ (x = 0 => y' = y) ]_<<x,y>>

THEOREM ASSUME ASSUME NEW VARIABLE x, B(x) PROVE FALSE,
               \EE x : B(x)
        PROVE  FALSE
BY EEElim
====
