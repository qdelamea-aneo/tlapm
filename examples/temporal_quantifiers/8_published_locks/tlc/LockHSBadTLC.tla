----------------------------- MODULE LockHSBadTLC -----------------------------
(* LockHSBad has no step in which process 2 gives back the lock, although Lock *)
(* has one (LockTLC).  TLC finds no error, also in what the published model    *)
(* LockHS.cfg checks: three invariants, and the properties Spec and PSpec.     *)
EXTENDS LockHSBad
NoRelease2 == [][~(pc[2] = "l2" /\ pc'[2] = "l0")]_vars
================================================================================
