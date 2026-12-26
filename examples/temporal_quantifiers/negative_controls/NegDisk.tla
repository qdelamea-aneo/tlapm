-------------------------------- MODULE NegDisk --------------------------------
(* Negative controls for DiskRefine and DiskProps: every theorem is FALSE.     *)
(*   TrustDisk1    no prediction: the register is disk 1 while it works.  When *)
(*                 disk 1 breaks between the copies the register changes back. *)
(*   TrustDisk2    no prediction: the register is always disk 2.  A write that *)
(*                 was interrupted takes effect during the repair.             *)
(*   ReadAtOnce    no stuttering: a read has already taken effect when the     *)
(*                 request appears.                                            *)
(*   NoFairness    the liveness property without the fairness of DiskHigh.     *)
(*   StrongDurable after a crash too, a read returns the value known before.   *)
EXTENDS DiskProps

THEOREM TrustDisk1 ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE reg, NEW VARIABLE did,
         Inv(d1, d2, ok, pc, TRUE, 0), Low(d1, d2, ok, pc)!Break,
         reg = (IF ok THEN d1 ELSE d2), reg' = (IF ok' THEN d1' ELSE d2'),
         did = didBar(d2, ok, pc, TRUE, 0), did' = didBar(d2, ok, pc, TRUE, 0)'
  PROVE  [High(reg, did)!Next]_(High(reg, did)!vars)
BY DEF Inv, didBar, Low!Break, High!Next, High!vars, High!Work, High!AskWrite, High!AskRead,
       High!Do, High!End, High!Crash, High!Repair

THEOREM TrustDisk2 ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE reg, NEW VARIABLE did,
         Inv(d1, d2, ok, pc, FALSE, 0), Low(d1, d2, ok, pc)!Repair,
         reg = d2, reg' = d2',
         did = didBar(d2, ok, pc, FALSE, 0), did' = didBar(d2, ok, pc, FALSE, 0)'
  PROVE  [High(reg, did)!Next]_(High(reg, did)!vars)
BY DEF Inv, didBar, Low!Repair, High!Next, High!vars, High!Work, High!AskWrite, High!AskRead,
       High!Do, High!End, High!Crash, High!Repair

THEOREM ReadAtOnce ==
  ASSUME NEW VARIABLE d1, NEW VARIABLE d2, NEW VARIABLE ok, NEW VARIABLE pc,
         NEW VARIABLE p, NEW VARIABLE reg, NEW VARIABLE did,
         Inv(d1, d2, ok, pc, p, 0), Low(d1, d2, ok, pc)!AskRead, p' = p,
         reg = regBar(d1, d2, ok, p), reg' = regBar(d1, d2, ok, p)',
         did = didBar(d2, ok, pc, p, 0), did' = didBar(d2, ok, pc, p, 0)'
  PROVE  [High(reg, did)!Next]_(High(reg, did)!vars)
BY DEF Inv, regBar, didBar, Low!AskRead, High!Next, High!vars, High!Work, High!AskWrite,
       High!AskRead, High!Do, High!End, High!Crash, High!Repair

THEOREM NoFairness ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE did
  PROVE  High(reg, did)!Init /\ [][High(reg, did)!Next]_(High(reg, did)!vars) => Returns
<1>1. High(reg, did)!Init => st = "idle"  BY DEF High!Init
<1>. QED BY <1>1, PTL DEF Returns

THEOREM StrongDurable == LowSpec => [][st = "read" /\ st' = "idle" => ans' = ans]_<<st, ans>>
<1>1. (st' = "idle" => /\ st = "write" => ans' = arg
                       /\ st = "read" /\ ans # Unknown => ans' = ans)
        => (st = "read" /\ st' = "idle" => ans' = ans)
  OBVIOUS
<1>. QED BY <1>1, LowDurable, PTL DEF Durable, DurableA
================================================================================
