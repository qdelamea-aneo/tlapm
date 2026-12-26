------------------------------- MODULE DiskProps -------------------------------
(* EXAMPLE 4, continued.  A safety and a liveness property of the visible      *)
(* variables, proved for the simple specification DiskHigh and transferred to  *)
(* the two disks by the refinement.  Nothing about disks, copies or failures   *)
(* appears in these proofs.                                                    *)
(*                                                                             *)
(*   Durable   an acknowledged write returns its argument, and every read      *)
(*             returns the value that the user knows, as long as there was no  *)
(*             crash (ans = Unknown after a crash).  In particular, two reads  *)
(*             after a crash, with no write between them, return the same      *)
(*             value: this is what a wrong repair would break.                 *)
(*   Returns   the system is idle again and again: no request and no repair    *)
(*             is pending for ever.                                            *)
EXTENDS DiskRefine

DurableA == st' = "idle" => /\ st = "write" => ans' = arg
                            /\ st = "read" /\ ans # Unknown => ans' = ans
Durable  == [][DurableA]_<<st, ans>>
Returns  == []<>(st = "idle")
--------------------------------------------------------------------------------
LEMMA HighProps ==
  ASSUME NEW VARIABLE reg, NEW VARIABLE did
  PROVE  High(reg, did)!Spec => Durable /\ Returns
<1>. DEFINE Asked == st = "write" \/ st = "read"
            HInv == /\ st \in {"idle", "write", "read", "down"} /\ did \in BOOLEAN
                    /\ did = TRUE => Asked
                    /\ st = "write" /\ did = TRUE => reg = arg
                    /\ st \in {"idle", "read"} /\ ans # Unknown => reg = ans
                    /\ st = "down" => ans = Unknown
            Wk == High(reg, did)!Work
            Nx == [High(reg, did)!Next]_(High(reg, did)!vars)
<1>. USE DEF High!Next, High!Work, High!vars, High!AskWrite, High!AskRead, High!Do, High!End,
             High!Crash, High!Repair
<1>1. High(reg, did)!Init => HInv  BY DEF High!Init
<1>2. HInv /\ Nx => HInv'
  <2>1. SUFFICES ASSUME HInv, Nx PROVE HInv'  OBVIOUS
  <2>2. CASE (\E v \in Val : High(reg, did)!AskWrite(v)) \/ High(reg, did)!AskRead
    BY <2>1, <2>2
  <2>3. CASE High(reg, did)!Do  BY <2>1, <2>3
  <2>4. CASE High(reg, did)!End \/ High(reg, did)!Crash \/ High(reg, did)!Repair
    BY <2>1, <2>4
  <2>5. CASE UNCHANGED High(reg, did)!vars  BY <2>1, <2>5
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5
<1>3. HInv /\ Nx => [DurableA]_<<st, ans>>  BY DEF DurableA
<1>4. HInv => st = "idle" \/ (Asked /\ did = FALSE) \/ (Asked /\ did = TRUE) \/ st = "down"
  OBVIOUS
<1>5. HInv /\ Nx => 
        /\ Asked /\ did = FALSE => \/ (Asked /\ did = TRUE)' \/ (st = "down")'
                                   \/ ~Wk /\ (Asked /\ did = FALSE)'
        /\ Asked /\ did = TRUE  => \/ (st = "idle")' \/ (st = "down")'
                                   \/ ~Wk /\ (Asked /\ did = TRUE)'
        /\ st = "down"          => (st = "idle")' \/ (~Wk /\ (st = "down")')
  OBVIOUS
<1>6. HInv /\ ~(st = "idle") => High(reg, did)!CanWork
  <2>1. CASE st = "down"  BY <2>1, ExpandENABLED DEF High!CanWork
  <2>2. CASE Asked /\ did = FALSE  BY <2>2, ExpandENABLED DEF High!CanWork
  <2>3. CASE Asked /\ did = TRUE   BY <2>3, ExpandENABLED DEF High!CanWork
  <2>. QED BY <1>4, <2>1, <2>2, <2>3
<1>7. <<Wk>>_(High(reg, did)!vars) => Wk  OBVIOUS
<1>. HIDE DEF HInv, Asked, Wk
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, PTL
         DEF High!Spec, High!Fair, High!CanWork, Durable, Returns, Wk

THEOREM HighDurable == HighSpec => Durable /\ Returns
BY HighProps, EEElim

THEOREM LowDurable == LowSpec => Durable /\ Returns
BY Implements, HighDurable, PTL
================================================================================
