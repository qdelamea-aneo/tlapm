------------------------------- MODULE SnapSpec -------------------------------
(* What a linearizable snapshot memory is: the module LinearSnapshot of        *)
(* section 6.1 of "Auxiliary Variables in TLA+", written out for the two kinds *)
(* of processes.  Every operation has three steps.  Begin and End are visible. *)
(* Between them there is exactly one internal step, DoRd or DoWr, that         *)
(* executes the whole operation on the memory in one step: this step is the    *)
(* linearization point.                                                        *)
CONSTANTS Readers, Writers, RegVals, InitVal,
          Busy,               \* rd[i] = Busy: a read by i is in progress
          Idle                \* wr[j] = Idle: no write by j is in progress

MemVals == [Writers -> RegVals]
InitMem == [j \in Writers |-> InitVal]
ASSUME InitVal \in RegVals /\ Busy \notin MemVals /\ Idle \notin RegVals

VARIABLES rd, wr,             \* visible: as in SnapAlgo
          mem,                \* internal: the memory
          out,                \* internal: the snapshot taken for i, Busy before DoRd
          todo                \* internal: the write that j has not done yet, or Idle
vars == <<rd, wr, mem, out, todo>>

Init == /\ rd = [i \in Readers |-> InitMem]
        /\ wr = [j \in Writers |-> Idle]
        /\ mem = InitMem
        /\ out = [i \in Readers |-> InitMem]
        /\ todo = [j \in Writers |-> Idle]

BeginWr(j, v) == /\ wr[j] = Idle
                 /\ wr' = [wr EXCEPT ![j] = v]
                 /\ todo' = [todo EXCEPT ![j] = v]
                 /\ UNCHANGED <<rd, mem, out>>
DoWr(j)       == /\ wr[j] # Idle /\ todo[j] = wr[j]
                 /\ mem' = [mem EXCEPT ![j] = wr[j]]
                 /\ todo' = [todo EXCEPT ![j] = Idle]
                 /\ UNCHANGED <<rd, wr, out>>
EndWr(j)      == /\ wr[j] # Idle /\ todo[j] = Idle
                 /\ wr' = [wr EXCEPT ![j] = Idle]
                 /\ UNCHANGED <<rd, mem, out, todo>>

BeginRd(i)    == /\ rd[i] # Busy
                 /\ rd' = [rd EXCEPT ![i] = Busy]
                 /\ out' = [out EXCEPT ![i] = Busy]
                 /\ UNCHANGED <<wr, mem, todo>>
DoRd(i)       == /\ rd[i] = Busy /\ out[i] = Busy
                 /\ out' = [out EXCEPT ![i] = mem]
                 /\ UNCHANGED <<rd, wr, mem, todo>>
EndRd(i)      == /\ rd[i] = Busy /\ out[i] # Busy
                 /\ rd' = [rd EXCEPT ![i] = out[i]]
                 /\ UNCHANGED <<wr, mem, out, todo>>

Next == \/ \E i \in Readers : BeginRd(i) \/ DoRd(i) \/ EndRd(i)
        \/ \E j \in Writers : \/ \E v \in RegVals : BeginWr(j, v)
                              \/ DoWr(j) \/ EndWr(j)
Spec == Init /\ [][Next]_vars

(* With fairness: every read and every write ends *)
FairRd(i) == WF_vars(DoRd(i) \/ EndRd(i))
FairWr(j) == WF_vars(DoWr(j) \/ EndWr(j))
CanRd(i)  == ENABLED <<DoRd(i) \/ EndRd(i)>>_vars    \* used in the proofs only
CanWr(j)  == ENABLED <<DoWr(j) \/ EndWr(j)>>_vars    \* used in the proofs only
FairSpec  == Spec /\ (\A i \in Readers : FairRd(i)) /\ (\A j \in Writers : FairWr(j))
================================================================================
