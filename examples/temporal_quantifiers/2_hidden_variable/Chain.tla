------------------------------- MODULE Chain -------------------------------
(* Transitivity of refinement with hiding at each level.  No refinement     *)
(* mapping has to be composed: the \EE formulas are atoms of PTL.           *)
EXTENDS TwoStageFIFO, RingTwoStage

THEOREM RingImplementsFIFO == Ring => FIFO
BY RingImplementsTwoStage, TwoStageImplementsFIFO, PTL

(* the same for an implementation whose variables are declared (visible)    *)
VARIABLES reg0, arr0, hd0, cnt0
THEOREM VisibleRing == Low(reg0, arr0, hd0, cnt0)!Spec => FIFO
<1>1. Low(reg0, arr0, hd0, cnt0)!Spec => Ring  BY EEIntro
<1> QED BY <1>1, RingImplementsFIFO, PTL
=============================================================================
