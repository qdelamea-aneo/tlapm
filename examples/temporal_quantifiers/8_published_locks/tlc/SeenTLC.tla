-------------------------------- MODULE SeenTLC --------------------------------
(* The published refinements use two mappings, and neither is the inverse of   *)
(* the other.  LockHS gives a state of Peterson; the mapping of Peterson gives *)
(* back a state of Lock.  TLC finds that SeenPc is violated: when a process    *)
(* has just taken the lock, pc is "cs", but it comes back as "l1".             *)
EXTENDS LockHS
ppcHS  == [p \in ProcSet |-> pc_translation(p, pc[p], s)]
SeenPc == pc = [p \in ProcSet |-> P!pc_translation(ppcHS[p])]
================================================================================
