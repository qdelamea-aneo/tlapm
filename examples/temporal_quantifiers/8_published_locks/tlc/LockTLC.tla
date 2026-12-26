-------------------------------- MODULE LockTLC --------------------------------
(* Lock has a step in which process 2 gives back the lock: TLC finds that      *)
(* NoRelease2 is violated.                                                     *)
EXTENDS Lock
NoRelease2 == [][~(pc[2] = "l2" /\ pc'[2] = "l0")]_vars
================================================================================
