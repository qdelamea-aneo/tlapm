---------------------------- MODULE NegLockPeterson ----------------------------
(* Negative controls for LockPetersonEquiv: every theorem of this module is    *)
(* FALSE.  Each one is the refinement of one step, without one variable.       *)
(*   NoProphecy    p says nothing about the process that takes the lock.  If   *)
(*                 it is wrong, the other process has already gone to a3.      *)
(*   OneStep       only one step is inserted before l1.  The step l0 of Lock   *)
(*                 puts the process at a2, without the step a1 of Peterson.    *)
EXTENDS LockPetersonEquiv

THEOREM NoProphecy ==
  ASSUME NEW VARIABLE p, NEW VARIABLE s, NEW VARIABLE m, NEW VARIABLE h,
         TypeOK, LockInv, p \in 1..2, s = 0, m = 2, h \in 1..2,
         l1(1), p' \in 1..2, m' = 0, s' = 0, h' = h
  PROVE  Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a3(1)
BY DEF TypeOK, LockInv, lockcs, ProcSet, l1, ppcBar, cBar, Entering, Pet!a3, Pet!Other

THEOREM OneStep ==
  ASSUME NEW VARIABLE p, NEW VARIABLE s, NEW VARIABLE m, NEW VARIABLE h,
         TypeOK, LockInv, p = 1, s = 0, m = 0, h \in 1..2, lock = 1, pc[2] = "l0",
         l0(1), p' = p, m' = 2, s' = 1, h' = h
  PROVE  Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a0(1)
BY DEF TypeOK, LockInv, lockcs, ProcSet, l0, ppcBar, cBar, Entering, Pet!a0
================================================================================
