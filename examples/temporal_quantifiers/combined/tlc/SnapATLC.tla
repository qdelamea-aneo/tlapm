------------------------------- MODULE SnapATLC -------------------------------
(* TLC check of SnapStep1: SnapAlgo    with the history variable h implements  *)
(* SnapLate.                                                                   *)
EXTENDS SnapAlgo, Sequences
CONSTANT MaxNum
VARIABLE h
MemOf(m) == [j \in Writers |-> m[j][1]]
Late == INSTANCE SnapLate WITH
  mem  <- MemOf(imem),
  seen <- [i \in Readers |-> [k \in 1..Len(h[i]) |-> MemOf(h[i][k])]],
  todo <- [j \in Writers |-> IF wr[j] = Idle \/ imem[j][2] = num[j] THEN Idle ELSE wr[j]]
InitA == Init /\ h = [i \in Readers |-> << >>]
NextA == Next /\ h' = [i \in Readers |->
                         IF rd'[i] # Busy THEN << >>
                         ELSE IF rd[i] # Busy THEN <<imem'>>
                         ELSE IF imem' # imem THEN Append(h[i], imem') ELSE h[i]]
SpecA == InitA /\ [][NextA]_<<vars, h>>
Bound == \A j \in Writers : num[j] =< MaxNum
Old(a, b) == a # NotRead => (a[2] =< b[2] /\ (a[2] = b[2] => a = b))
Inv == \A i \in Readers : rd[i] = Busy =>
         /\ h[i] # << >> /\ h[i][Len(h[i])] = imem
         /\ \E c \in 1..Len(h[i]) :
              /\ \A j \in Writers : Old(scan1[i][j], h[i][c][j])
              /\ \A j \in Writers : scan2[i][j] # NotRead => Old(h[i][c][j], scan2[i][j])
Refines == Late!Spec
================================================================================
