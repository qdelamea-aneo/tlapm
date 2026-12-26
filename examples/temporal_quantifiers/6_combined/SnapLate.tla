------------------------------- MODULE SnapLate -------------------------------
(* An intermediate specification: the module NewLinearSnapshot of section 6.2  *)
(* of "Auxiliary Variables in TLA+".                                           *)
(*                                                                             *)
(* The memory mem is one variable.  A read returns ANY of the values that mem  *)
(* has had since the read began, and chooses it when it ENDS.  For this, the   *)
(* internal variable seen keeps the sequence of these values for every reader  *)
(* in progress.                                                                *)
EXTENDS Integers, Sequences
CONSTANTS Readers, Writers, RegVals, InitVal,
          Busy,               \* rd[i] = Busy: a read by i is in progress
          Idle                \* wr[j] = Idle: no write by j is in progress

MemVals == [Writers -> RegVals]
InitMem == [j \in Writers |-> InitVal]
ASSUME InitVal \in RegVals /\ Busy \notin MemVals /\ Idle \notin RegVals

VARIABLES rd, wr,             \* visible: as in SnapAlgo
          mem,                \* internal: the memory
          seen,               \* internal: the values of mem during the read of i
          todo                \* internal: the write that j has not done yet, or Idle
vars == <<rd, wr, mem, seen, todo>>

Init == /\ rd = [i \in Readers |-> InitMem]
        /\ wr = [j \in Writers |-> Idle]
        /\ mem = InitMem
        /\ seen = [i \in Readers |-> << >>]
        /\ todo = [j \in Writers |-> Idle]

BeginWr(j, v) == /\ wr[j] = Idle
                 /\ wr' = [wr EXCEPT ![j] = v]
                 /\ todo' = [todo EXCEPT ![j] = v]
                 /\ UNCHANGED <<rd, mem, seen>>
DoWr(j)       == /\ wr[j] # Idle /\ todo[j] = wr[j]
                 /\ mem' = [mem EXCEPT ![j] = wr[j]]
                 /\ todo' = [todo EXCEPT ![j] = Idle]
                 /\ seen' = [i \in Readers |-> IF rd[i] = Busy THEN Append(seen[i], mem')
                                                               ELSE << >>]
                 /\ UNCHANGED <<rd, wr>>
EndWr(j)      == /\ wr[j] # Idle /\ todo[j] = Idle
                 /\ wr' = [wr EXCEPT ![j] = Idle]
                 /\ UNCHANGED <<rd, mem, seen, todo>>

BeginRd(i)    == /\ rd[i] # Busy
                 /\ rd' = [rd EXCEPT ![i] = Busy]
                 /\ seen' = [seen EXCEPT ![i] = <<mem>>]
                 /\ UNCHANGED <<wr, mem, todo>>
EndRd(i)      == /\ rd[i] = Busy
                 /\ \E k \in 1..Len(seen[i]) : rd' = [rd EXCEPT ![i] = seen[i][k]]
                 /\ seen' = [seen EXCEPT ![i] = << >>]
                 /\ UNCHANGED <<wr, mem, todo>>

Next == \/ \E i \in Readers : BeginRd(i) \/ EndRd(i)
        \/ \E j \in Writers : \/ \E v \in RegVals : BeginWr(j, v)
                              \/ DoWr(j) \/ EndWr(j)
Spec == Init /\ [][Next]_vars

(* With fairness: every read and every write ends *)
FairRd(i) == WF_vars(EndRd(i))
FairWr(j) == WF_vars(DoWr(j) \/ EndWr(j))
CanRd(i)  == ENABLED <<EndRd(i)>>_vars               \* used in the proofs only
CanWr(j)  == ENABLED <<DoWr(j) \/ EndWr(j)>>_vars    \* used in the proofs only
FairSpec  == Spec /\ (\A i \in Readers : FairRd(i)) /\ (\A j \in Writers : FairWr(j))
================================================================================
