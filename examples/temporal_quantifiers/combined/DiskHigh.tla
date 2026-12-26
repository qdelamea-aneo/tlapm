------------------------------- MODULE DiskHigh -------------------------------
(* A crash-safe register, as its user sees it.                                 *)
(*                                                                             *)
(* The user has one request in progress at a time.  The visible variables are: *)
(*    st    "idle", "write", "read" (request in progress) or "down"            *)
(*    arg   the argument of the last write request                             *)
(*    ans   what the user knows: the value of the last write acknowledged or   *)
(*          the last read answered, or Unknown after a crash                   *)
(* The register itself, reg, is internal.  A request takes effect in one       *)
(* internal step Do, between its beginning and its end; did tells whether the  *)
(* step was made.  A crash may interrupt a request.  Then the request has      *)
(* taken effect before the crash, or it never will: the register does not      *)
(* change while the system is down.  (This is called strict linearizability.)  *)
CONSTANTS Val, InitVal, Unknown
VARIABLES st, arg, ans,       \* visible
          reg, did            \* internal
vars == <<st, arg, ans, reg, did>>

Init == st = "idle" /\ arg = InitVal /\ ans = InitVal /\ reg = InitVal /\ did = FALSE

AskWrite(v) == st = "idle" /\ st' = "write" /\ arg' = v /\ UNCHANGED <<ans, reg, did>>
AskRead     == st = "idle" /\ st' = "read" /\ UNCHANGED <<arg, ans, reg, did>>
Do     == /\ st \in {"write", "read"} /\ did = FALSE /\ did' = TRUE
          /\ reg' = IF st = "write" THEN arg ELSE reg
          /\ UNCHANGED <<st, arg, ans>>
End    == /\ st \in {"write", "read"} /\ did = TRUE
          /\ st' = "idle" /\ ans' = reg /\ did' = FALSE /\ UNCHANGED <<arg, reg>>
Crash  == st # "down" /\ st' = "down" /\ ans' = Unknown /\ did' = FALSE /\ UNCHANGED <<arg, reg>>
Repair == st = "down" /\ st' = "idle" /\ UNCHANGED <<arg, ans, reg, did>>

Work == Do \/ End \/ Repair
Next == (\E v \in Val : AskWrite(v)) \/ AskRead \/ Crash \/ Work
CanWork == ENABLED <<Work>>_vars        \* used in the proofs only
Fair    == WF_vars(Work)
Spec    == Init /\ [][Next]_vars /\ Fair
================================================================================
