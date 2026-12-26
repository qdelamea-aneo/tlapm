------------------------------- MODULE SnapAlgo -------------------------------
(* The simplified snapshot algorithm of Afek et al., after section 6.3 of      *)
(* "Auxiliary Variables in TLA+" (Lamport, Merz).                              *)
(*                                                                             *)
(* Every writer owns one register of a shared memory.  A write is one atomic   *)
(* action, DoWr, which stores the value with the number of the write, so that  *)
(* two different writes never store the same pair.  A reader wants a snapshot  *)
(* of ALL registers, but can only read one register at a time.  It reads them  *)
(* all (Rd1), then reads them all again (Rd2); if both scans have found the    *)
(* same pairs, it returns their values, otherwise it starts again (TryEnd).    *)
(*                                                                             *)
(* Differences with the module of the paper: the interface is split into rd    *)
(* (readers) and wr (writers), and a register not yet read by a scan holds the *)
(* value NotRead, instead of being outside the domain of a partial function.   *)
EXTENDS Integers
CONSTANTS Readers, Writers, RegVals, InitVal,
          Busy,               \* rd[i] = Busy: a read by i is in progress
          Idle,               \* wr[j] = Idle: no write by j is in progress
          NotRead

MemVals == [Writers -> RegVals]
InitMem == [j \in Writers |-> InitVal]
Cells   == RegVals \X Nat
ASSUME InitVal \in RegVals /\ Busy \notin MemVals /\ Idle \notin RegVals /\ NotRead \notin Cells

VARIABLES
  rd,         \* visible: rd[i] is the last snapshot returned to reader i, or Busy
  wr,         \* visible: wr[j] is the value that writer j is writing, or Idle
  imem,       \* internal: the shared memory, imem[j] = <<value, number of the write>>
  num,        \* internal: num[j] is the number of writes begun by writer j
  scan1, scan2       \* internal: the registers read by the two scans of the readers

vars == <<rd, wr, imem, num, scan1, scan2>>

Init == /\ rd = [i \in Readers |-> InitMem]
        /\ wr = [j \in Writers |-> Idle]
        /\ imem = [j \in Writers |-> <<InitVal, 0>>]
        /\ num = [j \in Writers |-> 0]
        /\ scan1 = [i \in Readers |-> [j \in Writers |-> NotRead]]
        /\ scan2 = [i \in Readers |-> [j \in Writers |-> NotRead]]

BeginWr(j, v) == /\ wr[j] = Idle
                 /\ wr' = [wr EXCEPT ![j] = v]
                 /\ num' = [num EXCEPT ![j] = num[j] + 1]
                 /\ UNCHANGED <<rd, imem, scan1, scan2>>
DoWr(j)       == /\ wr[j] # Idle /\ imem[j][2] # num[j]
                 /\ imem' = [imem EXCEPT ![j] = <<wr[j], num[j]>>]
                 /\ UNCHANGED <<rd, wr, num, scan1, scan2>>
EndWr(j)      == /\ wr[j] # Idle /\ imem[j][2] = num[j]
                 /\ wr' = [wr EXCEPT ![j] = Idle]
                 /\ UNCHANGED <<rd, imem, num, scan1, scan2>>

Complete(f) == \A j \in Writers : f[j] # NotRead

BeginRd(i) == /\ rd[i] # Busy
              /\ rd' = [rd EXCEPT ![i] = Busy]
              /\ UNCHANGED <<wr, imem, num, scan1, scan2>>
Rd1(i, j)  == /\ rd[i] = Busy /\ scan1[i][j] = NotRead
              /\ scan1' = [scan1 EXCEPT ![i][j] = imem[j]]
              /\ UNCHANGED <<rd, wr, imem, num, scan2>>
Rd2(i, j)  == /\ rd[i] = Busy /\ Complete(scan1[i]) /\ scan2[i][j] = NotRead
              /\ scan2' = [scan2 EXCEPT ![i][j] = imem[j]]
              /\ UNCHANGED <<rd, wr, imem, num, scan1>>
TryEnd(i)  == /\ rd[i] = Busy /\ Complete(scan1[i]) /\ Complete(scan2[i])
              /\ rd' = IF scan1[i] = scan2[i]
                         THEN [rd EXCEPT ![i] = [j \in Writers |-> scan1[i][j][1]]]
                         ELSE rd
              /\ scan1' = [scan1 EXCEPT ![i] = [j \in Writers |-> NotRead]]
              /\ scan2' = [scan2 EXCEPT ![i] = [j \in Writers |-> NotRead]]
              /\ UNCHANGED <<wr, imem, num>>

Next == \/ \E i \in Readers : \/ BeginRd(i) \/ TryEnd(i)
                              \/ \E j \in Writers : Rd1(i, j) \/ Rd2(i, j)
        \/ \E j \in Writers : \/ \E v \in RegVals : BeginWr(j, v)
                              \/ DoWr(j) \/ EndWr(j)
Spec == Init /\ [][Next]_vars
================================================================================
