-------------------------------- MODULE NegSnap --------------------------------
(* Negative controls for SnapStep2: every theorem of this module is FALSE.     *)
(*   NoStuttering   the reads are linearized by the write itself, not by steps *)
(*                  of their own: memory and results change in the same step.  *)
(*   AllAtOnce      one stuttering step linearizes all the pending reads.      *)
(*   AlwaysFirst    no prediction: every read is linearized when it begins.    *)
(*   AlwaysLast     no prediction: ... at the last write before it ends.       *)
EXTENDS SnapStep2

Types(mem, seen, p) == /\ rd \in [Readers -> MemVals \cup {Busy}]
                       /\ wr \in [Writers -> RegVals \cup {Idle}]
                       /\ mem \in MemVals /\ seen \in [Readers -> Seq(MemVals)]
                       /\ p \in [Readers -> Pos]

THEOREM NoStuttering ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo, NEW VARIABLE p,
         NEW VARIABLE out, NEW j \in Writers, NEW r \in Readers, Types(mem, seen, p),
         rd[r] = Busy, seen[r] # << >>, p[r] = Len(seen[r]) + 1, p' = p,
         Late(mem, seen, todo)!DoWr(j), mem' # mem,
         out = outBar(seen, p, {}), out' = outBar(seen, p, {})'
  PROVE  Lin(mem, out, todo)!Next
BY Assump DEF Params, Types, outBar, Known, Late!DoWr, Lin!Next, Lin!DoWr, Lin!DoRd,
     Lin!BeginRd, Lin!EndRd, Lin!BeginWr, Lin!EndWr

THEOREM AllAtOnce ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo, NEW VARIABLE p,
         NEW VARIABLE q, NEW VARIABLE out, Inv(mem, seen, todo, p, q),
         UNCHANGED <<rd, wr, mem, seen, todo, p>>, q # {}, q' = {},
         \A i \in q : Known(seen, p, i),
         out = outBar(seen, p, q), out' = outBar(seen, p, q)'
  PROVE  Lin(mem, out, todo)!Next
BY Assump DEF Params, Inv, TypeInv, ReadInv, outBar, Known, Lin!Next, Lin!DoWr, Lin!DoRd,
     Lin!BeginRd, Lin!EndRd, Lin!BeginWr, Lin!EndWr

THEOREM AlwaysFirst ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo, NEW VARIABLE out,
         NEW r \in Readers, rd \in [Readers -> MemVals \cup {Busy}],
         seen \in [Readers -> Seq(MemVals)], seen[r] # << >>,
         Late(mem, seen, todo)!EndRd(r),
         out = [i \in Readers |-> IF rd[i] # Busy THEN rd[i] ELSE seen[i][1]],
         out' = [i \in Readers |-> IF rd'[i] # Busy THEN rd'[i] ELSE seen'[i][1]]
  PROVE  Lin(mem, out, todo)!Next
BY Assump DEF Params, Late!EndRd, Lin!Next, Lin!DoWr, Lin!DoRd,
     Lin!BeginRd, Lin!EndRd, Lin!BeginWr, Lin!EndWr

THEOREM AlwaysLast ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo, NEW VARIABLE out,
         NEW r \in Readers, rd \in [Readers -> MemVals \cup {Busy}],
         seen \in [Readers -> Seq(MemVals)], seen[r] # << >>, mem = seen[r][Len(seen[r])],
         Late(mem, seen, todo)!EndRd(r),
         out = [i \in Readers |-> IF rd[i] # Busy THEN rd[i] ELSE mem],
         out' = [i \in Readers |-> IF rd'[i] # Busy THEN rd'[i] ELSE mem']
  PROVE  Lin(mem, out, todo)!Next
BY Assump DEF Params, Late!EndRd, Lin!Next, Lin!DoWr, Lin!DoRd,
     Lin!BeginRd, Lin!EndRd, Lin!BeginWr, Lin!EndWr
================================================================================
