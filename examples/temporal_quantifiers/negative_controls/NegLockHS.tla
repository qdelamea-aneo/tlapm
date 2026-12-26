------------------------------- MODULE NegLockHS -------------------------------
(* Negative controls for LockHSExists: every theorem of this module is FALSE.  *)
(* Each one is about one step, or one state.                                   *)
(*   BadRelease    LockHSBad has a step for the step l2 of Lock.  It has none  *)
(*                 if h_turn = 1.                                              *)
(*   NoHistory     h_turn does not change in the first inserted step.  This is *)
(*                 not a step a2 of Peterson, which changes turn.              *)
(*   NoStuttering  no step is inserted after l1.  Peterson would go from a1    *)
(*                 to cs in one step.                                          *)
(*   OneMapping    the mapping of Peterson gives back the pc of Lock from the  *)
(*                 state of Peterson that LockHS computes.  It gives "l1" for  *)
(*                 a process that has just taken the lock.                     *)
EXTENDS LockHSExists

Bad(h_turn, s) == INSTANCE LockHSBad

THEOREM BadRelease ==
  ASSUME NEW VARIABLE h_turn, NEW VARIABLE s,
         TypeOK, LockInv, h_turn \in 1..2, s = Top,
         l2(2), h_turn' = h_turn, s' = s
  PROVE  Bad(h_turn, s)!NextHS
BY DEF TypeOK, LockInv, lockcs, ProcSet, l2, Top, Bad!NextHS, Bad!procHS, Bad!NoStutter,
       Bad!NoHistoryChange, Bad!top, Bad!l0, Bad!cs, Bad!l2, Bad!l1HS, Bad!l1, Bad!PostStutter

THEOREM NoHistory ==
  ASSUME NEW VARIABLE h_turn, NEW VARIABLE s,
         TypeOK, LockInv, h_turn \in 1..2, pc[1] = "cs", s = Rec(1, 2),
         UNCHANGED <<pc, lock>>, s' = Rec(1, 1), h_turn' = h_turn
  PROVE  HS(h_turn, s)!P!a2(1)
BY DEF TypeOK, LockInv, lockcs, ProcSet, Rec, Top, HS!P!a2, HS!P!Other, HS!ProcSet,
       HS!pc_translation, HS!c_translation, HS!top

THEOREM NoStuttering ==
  ASSUME NEW VARIABLE h_turn, NEW VARIABLE s,
         TypeOK, LockInv, h_turn \in 1..2, s = Top,
         l1(1), s' = Top, h_turn' = h_turn
  PROVE  HS(h_turn, s)!P!a1(1)
BY DEF TypeOK, LockInv, lockcs, ProcSet, l1, Rec, Top, HS!P!a1, HS!ProcSet,
       HS!pc_translation, HS!c_translation, HS!top

THEOREM OneMapping ==
  ASSUME NEW VARIABLE h_turn, NEW VARIABLE s, TypeOK, LockInv, SInv(s)
  PROVE  pc = [p \in ProcSet |->
                 HS(h_turn, s)!P!pc_translation(HS(h_turn, s)!pc_translation(p, pc[p], s))]
BY DEF TypeOK, LockInv, lockcs, ProcSet, SInv, Rec, Top, HS!P!pc_translation,
       HS!pc_translation, HS!top
================================================================================
