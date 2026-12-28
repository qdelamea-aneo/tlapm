--------------------------- MODULE RefusBegaiement ---------------------------
(* The theorem says: there is no behavior whose first step changes x.         *)
(* It is FALSE.  Everything is proved except the elimination of \EE s.        *)
EXTENDS QuizRefine
THEOREM NoFirstStep == ASSUME x' # x PROVE FALSE
<1>1. SUFFICES ASSUME NEW VARIABLE s, S!After(x, s)
               PROVE  FALSE
  BY StutterExists, EEElim
<1>2. S!AfterInit(x, s) /\ [S!AfterNext(x, s)]_<<s, x>>
  BY <1>1, PTL DEF S!After
<1>. QED BY <1>2 DEF S!AfterInit, S!AfterNext
================================================================================
