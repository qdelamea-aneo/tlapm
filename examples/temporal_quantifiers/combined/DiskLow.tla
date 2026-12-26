-------------------------------- MODULE DiskLow --------------------------------
(* A crash-safe register made of two disks.                                    *)
(*                                                                             *)
(* A write stores the value on disk 1, then on disk 2, then is acknowledged.   *)
(* A read returns the content of disk 1, or of disk 2 if disk 1 is broken.     *)
(* Disk 1 can break at any time, for ever, and nobody notices.  The system can *)
(* crash at any time; the content of the disks survives.  The repair copies    *)
(* disk 1 to disk 2 if disk 1 still works.                                     *)
(*                                                                             *)
(* After a crash between the two copies, disk 1 has the new value and disk 2   *)
(* has the old one.  Whether the write has taken effect depends on what comes  *)
(* later: if disk 1 breaks before the repair, the old value comes back.        *)
CONSTANTS Val, InitVal, Unknown
VARIABLES st, arg, ans,       \* visible, as in DiskHigh
          d1, d2,             \* internal: the content of the two disks
          ok,                 \* internal: disk 1 works
          pc                  \* internal: the next step of a write: 1, 2 or 3
vars == <<st, arg, ans, d1, d2, ok, pc>>

Init == /\ st = "idle" /\ arg = InitVal /\ ans = InitVal
        /\ d1 = InitVal /\ d2 = InitVal /\ ok = TRUE /\ pc = "copy1"

AskWrite(v) == /\ st = "idle" /\ st' = "write" /\ arg' = v
               /\ UNCHANGED <<ans, d1, d2, ok, pc>>
AskRead     == st = "idle" /\ st' = "read" /\ UNCHANGED <<arg, ans, d1, d2, ok, pc>>
Copy1    == /\ st = "write" /\ pc = "copy1" /\ pc' = "copy2"
            /\ d1' = IF ok THEN arg ELSE d1
            /\ UNCHANGED <<st, arg, ans, d2, ok>>
Copy2    == /\ st = "write" /\ pc = "copy2" /\ pc' = "ack" /\ d2' = arg
            /\ UNCHANGED <<st, arg, ans, d1, ok>>
EndWrite == /\ st = "write" /\ pc = "ack" /\ pc' = "copy1"
            /\ st' = "idle" /\ ans' = arg /\ UNCHANGED <<arg, d1, d2, ok>>
EndRead  == /\ st = "read" /\ st' = "idle" /\ ans' = IF ok THEN d1 ELSE d2
            /\ UNCHANGED <<arg, d1, d2, ok, pc>>
Repair   == /\ st = "down" /\ st' = "idle"
            /\ d2' = IF ok THEN d1 ELSE d2
            /\ UNCHANGED <<arg, ans, d1, ok, pc>>
Break    == ok = TRUE /\ ok' = FALSE /\ UNCHANGED <<st, arg, ans, d1, d2, pc>>
Crash    == /\ st # "down" /\ st' = "down" /\ ans' = Unknown /\ pc' = "copy1"
            /\ UNCHANGED <<arg, d1, d2, ok>>

Work == Copy1 \/ Copy2 \/ EndWrite \/ EndRead \/ Repair
Next == (\E v \in Val : AskWrite(v)) \/ AskRead \/ Break \/ Crash \/ Work
CanWork == ENABLED <<Work>>_vars        \* used in the proofs only
Fair    == WF_vars(Work)
Spec    == Init /\ [][Next]_vars /\ Fair
================================================================================
