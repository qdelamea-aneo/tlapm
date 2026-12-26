------------------------------ MODULE NegSnapScan ------------------------------
(* Negative controls for the algorithm of example 3 (invariant of SnapStep1):  *)
(* every theorem of this module is FALSE.                                      *)
(*   OneScan    one complete scan is enough: the values may come from          *)
(*              different moments.                                             *)
(*   NoNumbers  the scans are compared by their values, not by the pairs:      *)
(*              a register may have changed twice (the ABA problem).           *)
EXTENDS SnapStep1

THEOREM OneScan ==
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, Typed(s1, s2, hi, m), ReadInv(Busy, s1, s2, hi, m),
         \A j \in Writers : s1[j] # NotRead
  PROVE  \E c \in 1..Len(hi) : MemOf(hi[c]) = MemOf(s1)
BY Assump, OldFacts DEF Params, ReadInv, Cut, Typed, IMemVals, MemOf

THEOREM NoNumbers ==
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, Typed(s1, s2, hi, m), ReadInv(Busy, s1, s2, hi, m),
         \A j \in Writers : s1[j] # NotRead /\ s2[j] # NotRead, MemOf(s1) = MemOf(s2)
  PROVE  \E c \in 1..Len(hi) : MemOf(hi[c]) = MemOf(s1)
BY Assump, OldFacts DEF Params, ReadInv, Cut, Typed, IMemVals, MemOf
================================================================================
