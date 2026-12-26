---- MODULE enabledrules_declaration_kind_stest ----
(* The domain of `a` is constant, but the assumption `a \in {FALSE}` is about
   the current step, because `a` is an action. The lemma is false for the
   action `x' = 1` and a step that does not satisfy it. *)
EXTENDS TLAPS
VARIABLE x

LEMMA ASSUME NEW ACTION a \in {FALSE}
      PROVE  ENABLED (x' = 1 /\ a) => ENABLED FALSE
<1>1. (x' = 1 /\ a) => FALSE
  OBVIOUS
<1> QED BY <1>1, ENABLEDrules
====
sany-rejects: ***Parse Error***
