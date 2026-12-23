---- MODULE tquant_aaintro_assumed_sequent_stest ----
(* The sequent given to AAIntro is an assumption of the theorem: it only
   speaks about the variants of the current behavior of the same length.
   The theorem is false: on a behavior whose first step changes y, no
   variant of the same length satisfies B(x), so the assumption holds;
   but \EE x : B(x) holds (insert a step that sets x to 1 first), hence
   \AA x : ~B(x) does not. *)
EXTENDS TLAPS
VARIABLE y
B(x) == (x = 0) /\ [][ x' = 1 /\ (x = 0 => y' = y) ]_<<x,y>>

THEOREM ASSUME ASSUME NEW VARIABLE x PROVE ~B(x)
        PROVE  \AA x : ~B(x)
BY AAIntro
====
