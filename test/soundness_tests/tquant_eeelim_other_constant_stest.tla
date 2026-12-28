---- MODULE tquant_eeelim_other_constant_stest ----
(* The c of the theorem L is not the c of this module, which is the one of
   EEConclusionFirst.  The message says where each one is declared. *)
EXTENDS EEConclusionFirst, EEConclusionOther
THEOREM (\EE x : x = y /\ c = 0) => c = 0
  BY L, EEElim
====
