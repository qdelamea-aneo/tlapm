-------------------------------- MODULE DiskTLC --------------------------------
(* TLC check of the refinement of DiskRefine, fairness included.               *)
EXTENDS DiskLow, Integers
VARIABLES p, s
High == INSTANCE DiskHigh WITH
          reg <- IF ok /\ p THEN d1 ELSE d2,
          did <- IF st = "read" THEN s = 0
                 ELSE st = "write" /\ (pc = "ack" \/ (pc = "copy2" /\ ((ok /\ p) \/ d2 = arg)))
Split == ok /\ d1 # d2
InitA == Init /\ p \in BOOLEAN /\ s = 0
NextA == \/ /\ s = 0 /\ Next /\ (IF Split /\ ~Split' THEN ok' = p /\ p' \in BOOLEAN ELSE p' = p)
            /\ s' = IF st' = "read" /\ st # "read" THEN 1 ELSE 0
         \/ s # 0 /\ UNCHANGED <<vars, p>> /\ s' = s - 1
SpecA == InitA /\ [][NextA]_<<vars, p, s>> /\ WF_vars(Work)
Inv == /\ (pc # "copy1" => st = "write")
       /\ (ok /\ st \in {"idle", "read"} => d1 = d2)
       /\ (ok /\ st = "write" /\ pc = "copy1" => d1 = d2)
       /\ (ok /\ pc = "copy2" => d1 = arg)
       /\ (pc = "ack" => d2 = arg /\ (ok => d1 = arg))
       /\ s \in {0, 1} /\ (s = 1 => st = "read")
Refines == High!Spec
Safe == [][st' = "idle" => /\ st = "write" => ans' = arg
                           /\ st = "read" /\ ans # Unknown => ans' = ans]_<<st, ans>>
Live == []<>(st = "idle")
================================================================================
