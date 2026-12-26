------------------------------- MODULE SnapStep2 -------------------------------
(* The snapshot, second half.  SnapLate implements SnapSpec, by a PROPHECY     *)
(* ARRAY and a STUTTERING variable.                                            *)
(*                                                                             *)
(*    (\EE mem, seen, todo : Late(mem, seen, todo)!Spec)                       *)
(*          =>  \EE mem, out, todo : Lin(mem, out, todo)!Spec                  *)
(*                                                                             *)
(* In SnapLate a read chooses its result when it ends, among the values that   *)
(* the memory has had.  In SnapSpec it takes the memory as it is at one step,  *)
(* DoRd, its linearization point.  Two things are missing.                     *)
(*  1. When the memory has the value that the read will return, nobody knows   *)
(*     that it will be this one: a prediction is needed, and one for every     *)
(*     reader, since several reads are in progress at the same time.           *)
(*     p[i] predicts the position, in seen[i], of the value that EndRd(i)      *)
(*     returns.                                                                *)
(*  2. SnapLate has no step for DoRd.  The read i is linearized just after the *)
(*     step that gives seen[i] the length p[i]: this is BeginRd(i) when        *)
(*     p[i] = 1, and otherwise the write that produces the value.  One write   *)
(*     can be this step for SEVERAL readers, and each needs its own DoRd step. *)
(*     So the stuttering variable is a set: q is the set of the readers whose  *)
(*     DoRd step must be made now, before anything else happens.               *)
(*                                                                             *)
(* A read that never ends may have a wrong prediction (greater than any length *)
(* that seen[i] reaches).  Such a read is never linearized, which SnapSpec     *)
(* allows.  No correction of the prediction is needed.                         *)
EXTENDS Integers, Sequences, SequenceTheorems, FiniteSetTheorems, TLAPS
CONSTANTS Readers, Writers, RegVals, InitVal, Busy, Idle

MemVals == [Writers -> RegVals]
Params == /\ InitVal \in RegVals /\ Busy \notin MemVals /\ Idle \notin RegVals
ASSUME Assump == Params
VARIABLES rd, wr

Late(mem, seen, todo) == INSTANCE SnapLate
Lin(mem, out, todo)   == INSTANCE SnapSpec
LateSpec == \EE mem, seen, todo : Late(mem, seen, todo)!Spec
LinSpec  == \EE mem, out, todo : Lin(mem, out, todo)!Spec

Pos == Nat \ {0}
P == INSTANCE AuxProphecyArray WITH    \* a, b: values of <<rd, seen>>
       Index  <- Readers,
       Values <- Pos,
       Uses   <- LAMBDA i, a, b : a[2][i] # << >> /\ b[2][i] = << >>,
       Good   <- LAMBDA i, k, a, b : k \in 1..Len(a[2][i]) /\ b[1][i] = a[2][i][k]

(* The value that the read i will return is in seen[i] already                 *)
Known(s, p, i) == s[i] # << >> /\ p[i] =< Len(s[i])
Q == INSTANCE AuxStutterSet WITH       \* a, b: values of <<rd, wr, mem, seen, todo, p>>
       InitTasks <- LAMBDA a : {},
       Tasks     <- LAMBDA a, b : {i \in Readers : Known(b[4], b[6], i) /\ ~Known(a[4], a[6], i)}

(* The refinement mapping; mem and todo are unchanged *)
outBar(seen, p, q) ==
  [i \in Readers |-> IF rd[i] # Busy THEN rd[i]
                     ELSE IF Known(seen, p, i) /\ i \notin q THEN seen[i][p[i]]
                     ELSE Busy]
--------------------------------------------------------------------------------
TypeInv(mem, seen, todo, p, q) ==
  /\ rd \in [Readers -> MemVals \cup {Busy}]
  /\ wr \in [Writers -> RegVals \cup {Idle}]
  /\ mem \in MemVals
  /\ seen \in [Readers -> Seq(MemVals)]
  /\ p \in [Readers -> Pos]
  /\ q \in SUBSET Readers
ReadInv(rdi, si, pi, inq, m) ==
  IF rdi # Busy THEN si = << >> /\ ~inq
                ELSE /\ si # << >> /\ si[Len(si)] = m
                     /\ inq => pi = Len(si)
Inv(mem, seen, todo, p, q) ==
  /\ TypeInv(mem, seen, todo, p, q)
  /\ \A i \in Readers : ReadInv(rd[i], seen[i], p[i], i \in q, mem)
PStep(seen, p) == P!ProphecyNext(<<rd, seen>>, p)
QStep(mem, seen, todo, p, q) == Q!StutterSetNext(<<rd, wr, mem, seen, todo, p>>, q)
(* These steps of SnapLate are the same steps of SnapSpec; used for fairness   *)
SameStep(mem, seen, todo, out) ==
  /\ \A i \in Readers : Late(mem, seen, todo)!EndRd(i) => Lin(mem, out, todo)!EndRd(i)
  /\ \A j \in Writers : /\ Late(mem, seen, todo)!DoWr(j)  => Lin(mem, out, todo)!DoWr(j)
                        /\ Late(mem, seen, todo)!EndWr(j) => Lin(mem, out, todo)!EndWr(j)

LEMMA Step ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         NEW VARIABLE p, NEW VARIABLE q, NEW VARIABLE out
  PROVE  /\ Inv(mem, seen, todo, p, q)
         /\ [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars)
         /\ [PStep(seen, p)]_<<p, <<rd, seen>>>>
         /\ [QStep(mem, seen, todo, p, q)]_<<q, <<rd, wr, mem, seen, todo, p>>>>
         /\ out = outBar(seen, p, q) /\ (out = outBar(seen, p, q))'
         => /\ Inv(mem, seen, todo, p, q)'
            /\ [Lin(mem, out, todo)!Next]_(Lin(mem, out, todo)!vars)
            /\ UNCHANGED <<rd, wr, mem, seen, todo, p>> \/ SameStep(mem, seen, todo, out)
<1>. USE Assump DEF Params
<1>. DEFINE I  == Inv(mem, seen, todo, p, q)
            TI == TypeInv(mem, seen, todo, p, q)
            RI(i) == ReadInv(rd[i], seen[i], p[i], i \in q, mem)
            X  == <<rd, wr, mem, seen, todo, p>>
            LN == [Lin(mem, out, todo)!Next]_(Lin(mem, out, todo)!vars)
            New == {i \in Readers : Known(seen', p', i) /\ ~Known(seen, p, i)}
            Same == SameStep(mem, seen, todo, out)
<1>. SUFFICES ASSUME I, [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars),
               [PStep(seen, p)]_<<p, <<rd, seen>>>>,
               [QStep(mem, seen, todo, p, q)]_<<q, X>>,
               out = outBar(seen, p, q), (out = outBar(seen, p, q))'
             PROVE  I' /\ LN /\ (X' = X \/ Same)
  OBVIOUS
<1>i. TI /\ \A i \in Readers : RI(i)  BY DEF Inv
(* The three kinds of joint steps *)
<1>q. \/ X' = X /\ q' = q
      \/ X' = X /\ \E e \in q : q' = q \ {e}
      \/ X' # X /\ q = {} /\ q' = New
  BY DEF QStep, Q!StutterSetNext
<1>p. \/ UNCHANGED <<p, rd, seen>>
      \/ /\ p' \in [Readers -> Pos]
         /\ \A i \in Readers :
              IF seen[i] # << >> /\ seen'[i] = << >>
                THEN p[i] \in 1..Len(seen[i]) /\ rd'[i] = seen[i][p[i]]
                ELSE p'[i] = p[i]
  BY DEF PStep, P!ProphecyNext
<1>1. CASE X' = X /\ q' = q
  <2>1. UNCHANGED <<rd, wr, mem, seen, todo, p, q>>  BY <1>1
  <2>2. I'  BY <2>1 DEF Inv, TypeInv
  <2>3. out' = out  BY <2>1 DEF outBar
  <2>. QED BY <2>1, <2>2, <2>3 DEF Lin!vars
<1>2. ASSUME X' = X, NEW e \in q, q' = q \ {e}  PROVE  I' /\ LN    \* DoRd(e)
  <2>1. UNCHANGED <<rd, wr, mem, seen, todo, p>>  BY <1>2
  <2>2. I'  BY <1>2, <2>1, <1>i DEF Inv, TypeInv, ReadInv
  <2>3. e \in Readers /\ RI(e)  BY <1>i DEF TypeInv
  <2>4. rd[e] = Busy /\ Known(seen, p, e) /\ seen[e][p[e]] = mem
    BY <2>3, <1>i DEF ReadInv, Known, TypeInv, Pos
  <2>5. out[e] = Busy  BY <1>2, <2>3, <2>4 DEF outBar
  <2>6. out' = [out EXCEPT ![e] = mem]
    BY <1>2, <2>1, <2>3, <2>4 DEF outBar
  <2>7. Lin(mem, out, todo)!DoRd(e)  BY <2>1, <2>4, <2>5, <2>6 DEF Lin!DoRd
  <2>. QED BY <2>2, <2>3, <2>7 DEF Lin!Next
<1>3. ASSUME X' # X, q = {}, q' = New  PROVE  I' /\ LN /\ Same
  <2>k. \A i \in Readers : (seen[i] = << >>) <=> (rd[i] # Busy)
    BY <1>i DEF ReadInv
  <2>n. New \subseteq Readers /\ \A i \in New : seen'[i] # << >>  BY DEF Known
  <2>z. \A i \in Readers : out[i] = IF rd[i] # Busy THEN rd[i]
                                   ELSE IF Known(seen, p, i) THEN seen[i][p[i]] ELSE Busy
    BY <1>3 DEF outBar
  <2>w. \A i \in Readers : out'[i] = IF rd'[i] # Busy THEN rd'[i]
                                   ELSE IF Known(seen', p', i) /\ i \notin New
                                          THEN seen'[i][p'[i]] ELSE Busy
    BY <1>3 DEF outBar
  <2>o. out \in [Readers -> UNION {{out[i]} : i \in Readers}] /\ DOMAIN out' = Readers
        /\ out' = [i \in Readers |-> out'[i]] /\ out = [i \in Readers |-> out[i]]
    BY DEF outBar
  <2>q. ASSUME UNCHANGED <<rd, mem, seen>>,           \* steps that readers do not see
               wr' \in [Writers -> RegVals \cup {Idle}]
        PROVE  I' /\ UNCHANGED <<out, p>>
    <3>1. p' = p  BY <1>p, <1>i, <2>q DEF TypeInv
    <3>2. New = {}  BY <2>q, <3>1
    <3>3. TI'  BY <1>i, <1>3, <2>q, <3>1, <3>2 DEF TypeInv
    <3>4. \A i \in Readers : ReadInv(rd'[i], seen'[i], p'[i], i \in q', mem')
      BY <1>i, <1>3, <2>q, <3>1, <3>2 DEF ReadInv
    <3>5. \A i \in Readers : out'[i] = out[i]  BY <2>q, <2>w, <2>z, <3>1, <3>2
    <3>. QED BY <2>o, <3>1, <3>3, <3>4, <3>5 DEF Inv
  <2>1. ASSUME NEW j \in Writers, NEW v \in RegVals, Late(mem, seen, todo)!BeginWr(j, v)
        PROVE  I' /\ LN
    <3>1. I' /\ out' = out  BY <1>i, <2>1, <2>q DEF Late!BeginWr, TypeInv
    <3>2. Lin(mem, out, todo)!BeginWr(j, v)  BY <2>1, <3>1 DEF Late!BeginWr, Lin!BeginWr
    <3>. QED BY <3>1, <3>2 DEF Lin!Next
  <2>2. ASSUME NEW j \in Writers, Late(mem, seen, todo)!EndWr(j)
        PROVE  I' /\ LN /\ Lin(mem, out, todo)!EndWr(j)
    <3>1. I' /\ out' = out  BY <1>i, <2>2, <2>q DEF Late!EndWr, TypeInv
    <3>2. Lin(mem, out, todo)!EndWr(j)  BY <2>2, <3>1 DEF Late!EndWr, Lin!EndWr
    <3>. QED BY <3>1, <3>2 DEF Lin!Next
  <2>3. ASSUME NEW j \in Writers, Late(mem, seen, todo)!DoWr(j)
        PROVE  I' /\ LN /\ Lin(mem, out, todo)!DoWr(j)
    <3>1. /\ rd' = rd /\ wr' = wr /\ mem' \in MemVals
          /\ seen' = [i \in Readers |-> IF rd[i] = Busy THEN Append(seen[i], mem') ELSE << >>]
      BY <2>3, <1>i DEF Late!DoWr, TypeInv, MemVals
    <3>2. \A i \in Readers :
            /\ rd[i] # Busy => seen'[i] = << >> /\ seen[i] = << >>
            /\ rd[i] = Busy => /\ seen'[i] = Append(seen[i], mem')
                              /\ seen[i] # << >> /\ seen'[i] # << >>
                              /\ Len(seen[i]) \in Nat /\ Len(seen'[i]) = Len(seen[i]) + 1
                              /\ seen'[i][Len(seen'[i])] = mem'
                              /\ \A k \in 1..Len(seen[i]) : seen'[i][k] = seen[i][k]
      BY <3>1, <2>k, <1>i DEF TypeInv
    <3>3. p' = p
      <4>1. \A i \in Readers : ~(seen[i] # << >> /\ seen'[i] = << >>)  BY <3>2
      <4>. QED BY <4>1, <1>p, <1>i DEF TypeInv
    <3>4. \A i \in Readers : p[i] \in Nat \ {0}  BY <1>i DEF TypeInv, Pos
    <3>5. \A i \in Readers : i \in New <=> rd[i] = Busy /\ p[i] = Len(seen[i]) + 1
      BY <3>2, <3>3, <3>4 DEF Known
    <3>6. TI'  BY <1>i, <1>3, <2>n, <3>1, <3>3 DEF TypeInv
    <3>7. \A i \in Readers : ReadInv(rd'[i], seen'[i], p'[i], i \in q', mem')
      BY <1>3, <3>1, <3>2, <3>3, <3>5 DEF ReadInv
    <3>8. \A i \in Readers : out'[i] = out[i]
      BY <2>z, <2>w, <3>1, <3>2, <3>3, <3>4, <3>5 DEF Known
    <3>9. out' = out  BY <2>o, <3>8
    <3>10. Lin(mem, out, todo)!DoWr(j)  BY <2>3, <3>9 DEF Late!DoWr, Lin!DoWr
    <3>. QED BY <3>6, <3>7, <3>10 DEF Lin!Next, Inv
  <2>4. ASSUME NEW r \in Readers, Late(mem, seen, todo)!BeginRd(r)
        PROVE  I' /\ LN
    <3>1. /\ rd[r] # Busy /\ rd' = [rd EXCEPT ![r] = Busy] /\ UNCHANGED <<wr, mem, todo>>
          /\ seen' = [seen EXCEPT ![r] = <<mem>>] /\ seen[r] = << >>
      BY <2>4, <2>k DEF Late!BeginRd
    <3>2. /\ rd'[r] = Busy /\ seen'[r] = <<mem>> /\ seen'[r] # << >>
          /\ Len(seen'[r]) = 1 /\ seen'[r][1] = mem
          /\ \A i \in Readers \ {r} : rd'[i] = rd[i] /\ seen'[i] = seen[i]
      BY <3>1, <1>i DEF TypeInv
    <3>3. p' = p
      <4>1. \A i \in Readers : ~(seen[i] # << >> /\ seen'[i] = << >>)  BY <3>2
      <4>. QED BY <4>1, <1>p, <1>i DEF TypeInv
    <3>4. New \subseteq {r} /\ (r \in New => p[r] = 1)
      BY <3>1, <3>2, <3>3, <1>i DEF Known, TypeInv, Pos
    <3>5. Known(seen', p', r) => r \in New  BY <3>1 DEF Known
    <3>6. TI'  BY <1>i, <1>3, <2>n, <3>1, <3>3 DEF TypeInv
    <3>7. \A i \in Readers : ReadInv(rd'[i], seen'[i], p'[i], i \in q', mem')
      BY <1>i, <1>3, <3>1, <3>2, <3>3, <3>4 DEF ReadInv
    <3>8. out'[r] = Busy /\ \A i \in Readers \ {r} : out'[i] = out[i]
      BY <2>z, <2>w, <3>2, <3>3, <3>4, <3>5 DEF Known
    <3>9. out' = [out EXCEPT ![r] = Busy]  BY <2>o, <3>8
    <3>10. Lin(mem, out, todo)!BeginRd(r)  BY <3>1, <3>9 DEF Lin!BeginRd
    <3>. QED BY <3>6, <3>7, <3>10 DEF Lin!Next, Inv
  <2>5. ASSUME NEW r \in Readers, Late(mem, seen, todo)!EndRd(r)
        PROVE  I' /\ LN /\ Lin(mem, out, todo)!EndRd(r)
    <3>1. /\ rd[r] = Busy /\ UNCHANGED <<wr, mem, todo>>
          /\ seen' = [seen EXCEPT ![r] = << >>]
          /\ \E k \in 1..Len(seen[r]) : rd' = [rd EXCEPT ![r] = seen[r][k]]
      BY <2>5 DEF Late!EndRd
    <3>2. /\ seen'[r] = << >> /\ seen[r] # << >>
          /\ \A i \in Readers \ {r} : rd'[i] = rd[i] /\ seen'[i] = seen[i]
          /\ rd' = [rd EXCEPT ![r] = rd'[r]]
      BY <3>1, <1>i DEF TypeInv, ReadInv
    <3>3. /\ p' \in [Readers -> Pos] /\ p[r] \in 1..Len(seen[r]) /\ rd'[r] = seen[r][p[r]]
          /\ \A i \in Readers \ {r} : p'[i] = p[i]
      BY <1>p, <3>2
    <3>4. rd'[r] \in MemVals  BY <3>3, <1>i DEF TypeInv
    <3>5. New = {}  BY <3>2, <3>3 DEF Known
    <3>6. TI'  BY <1>i, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5 DEF TypeInv
    <3>7. \A i \in Readers : ReadInv(rd'[i], seen'[i], p'[i], i \in q', mem')
      BY <1>i, <1>3, <3>1, <3>2, <3>3, <3>4, <3>5 DEF ReadInv
    <3>8. out[r] = rd'[r]  BY <2>z, <3>1, <3>2, <3>3, <1>i DEF Known, TypeInv
    <3>9. \A i \in Readers : out'[i] = out[i]
      BY <2>z, <2>w, <3>2, <3>3, <3>4, <3>5, <3>8 DEF Known
    <3>10. out' = out  BY <2>o, <3>9
    <3>11. Lin(mem, out, todo)!EndRd(r)  BY <3>1, <3>2, <3>4, <3>8, <3>10 DEF Lin!EndRd
    <3>. QED BY <3>6, <3>7, <3>11 DEF Lin!Next, Inv
  <2>6. ASSUME UNCHANGED Late(mem, seen, todo)!vars  PROVE  I' /\ LN
    <3>1. I' /\ out' = out  BY <1>i, <2>6, <2>q DEF Late!vars, TypeInv
    <3>. QED BY <2>6, <3>1 DEF Late!vars, Lin!vars
  <2>7. Same
    <3>1. ASSUME NEW i \in Readers, Late(mem, seen, todo)!EndRd(i)  PROVE Lin(mem, out, todo)!EndRd(i)  BY <2>5, <3>1
    <3>2. ASSUME NEW j \in Writers, Late(mem, seen, todo)!DoWr(j)  PROVE Lin(mem, out, todo)!DoWr(j)  BY <2>3, <3>2
    <3>3. ASSUME NEW j \in Writers, Late(mem, seen, todo)!EndWr(j)  PROVE Lin(mem, out, todo)!EndWr(j)  BY <2>2, <3>3
    <3>. QED BY <3>1, <3>2, <3>3 DEF SameStep
  <2>8. I' /\ LN  BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Late!Next
  <2>. QED BY <2>7, <2>8
<1>. QED BY <1>q, <1>1, <1>2, <1>3
--------------------------------------------------------------------------------
LEMMA Start ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         NEW VARIABLE p, NEW VARIABLE q, NEW VARIABLE out,
         Late(mem, seen, todo)!Init, P!ProphecyInit(p), Q!StutterSetInit(<<rd, wr, mem, seen, todo, p>>, q),
         out = outBar(seen, p, q)
  PROVE  Inv(mem, seen, todo, p, q) /\ Lin(mem, out, todo)!Init
<1>. USE Assump DEF Params, Late!Init, Late!InitMem, P!ProphecyInit, Q!StutterSetInit
<1>1. [j \in Writers |-> InitVal] \in MemVals  BY DEF MemVals
<1>2. TypeInv(mem, seen, todo, p, q)  BY <1>1 DEF TypeInv
<1>3. \A i \in Readers : rd[i] # Busy /\ seen[i] = << >>  BY <1>1
<1>4. Inv(mem, seen, todo, p, q)  BY <1>2, <1>3 DEF Inv, ReadInv
<1>5. out = rd  BY <1>3 DEF outBar
<1>. QED BY <1>4, <1>5 DEF Lin!Init, Lin!InitMem

LEMMA Refinement ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         NEW VARIABLE p, NEW VARIABLE q, NEW VARIABLE out
  PROVE  /\ Late(mem, seen, todo)!Spec
         /\ P!Prophecy(<<rd, seen>>, p)
         /\ Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
         /\ [](out = outBar(seen, p, q))
         => Lin(mem, out, todo)!Spec
<1>1. Late(mem, seen, todo)!Init /\ P!ProphecyInit(p) /\ Q!StutterSetInit(<<rd, wr, mem, seen, todo, p>>, q)
      /\ out = outBar(seen, p, q)
        => Inv(mem, seen, todo, p, q) /\ Lin(mem, out, todo)!Init
  BY Start
<1>. QED BY <1>1, Step, PTL
         DEF Late!Spec, Lin!Spec, P!Prophecy, Q!StutterSet, PStep, QStep
--------------------------------------------------------------------------------
(* An invariant of SnapLate alone, for the two existence lemmas                *)
LateInv(mem, seen) ==
  /\ rd \in [Readers -> MemVals \cup {Busy}]
  /\ wr \in [Writers -> RegVals \cup {Idle}]
  /\ mem \in MemVals /\ seen \in [Readers -> Seq(MemVals)]
  /\ \A i \in Readers : (seen[i] = << >>) <=> (rd[i] # Busy)
(* An action of SnapLate empties seen[i] only when the read of i ends          *)
LateEnd(seen) == \A i \in Readers : seen[i] # << >> /\ seen'[i] = << >>
                    => \E k \in 1..Len(seen[i]) : rd'[i] = seen[i][k]
FewReads == IsFiniteSet({i \in Readers : rd[i] = Busy})

LEMMA LateStep ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
  PROVE  /\ LateInv(mem, seen) /\ FewReads
         /\ [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars)
         => LateInv(mem, seen)' /\ FewReads' /\ [LateEnd(seen)]_<<rd, seen>>
<1>. DEFINE T == LateInv(mem, seen)
            U == LateEnd(seen)
            B == {i \in Readers : rd[i] = Busy}
<1>. USE Assump DEF Params, LateInv, LateEnd
<1>. SUFFICES ASSUME T, FewReads, [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars)
              PROVE  T' /\ FewReads' /\ U
  OBVIOUS
<1>1. CASE UNCHANGED Late(mem, seen, todo)!vars
  <2>1. T' /\ U  BY <1>1 DEF Late!vars
  <2>2. FewReads'  BY <1>1 DEF Late!vars, FewReads
  <2>. QED BY <2>1, <2>2
<1>2. ASSUME NEW j \in Writers,
             \/ \E v \in RegVals : Late(mem, seen, todo)!BeginWr(j, v)
             \/ Late(mem, seen, todo)!EndWr(j)
      PROVE  T' /\ FewReads' /\ U
  <2>1. T' /\ U  BY <1>2 DEF Late!BeginWr, Late!EndWr
  <2>2. FewReads'  BY <1>2 DEF Late!BeginWr, Late!EndWr, FewReads
  <2>. QED BY <2>1, <2>2
<1>3. ASSUME NEW j \in Writers, Late(mem, seen, todo)!DoWr(j)  PROVE T' /\ FewReads' /\ U
  <2>1. mem' \in MemVals  BY <1>3 DEF Late!DoWr, MemVals
  <2>2. \A i \in Readers : /\ seen'[i] = IF rd[i] = Busy THEN Append(seen[i], mem') ELSE << >>
                          /\ seen'[i] \in Seq(MemVals)
                          /\ (seen'[i] = << >>) <=> (rd[i] # Busy)
    BY <1>3, <2>1 DEF Late!DoWr
  <2>3. T' /\ U  BY <1>3, <2>1, <2>2 DEF Late!DoWr
  <2>4. FewReads'  BY <1>3 DEF Late!DoWr, FewReads
  <2>. QED BY <2>3, <2>4
<1>4. ASSUME NEW r \in Readers, Late(mem, seen, todo)!BeginRd(r)  PROVE T' /\ FewReads' /\ U
  <2>1. T' /\ U  BY <1>4 DEF Late!BeginRd
  <2>2. B' \subseteq B \cup {r}  BY <1>4 DEF Late!BeginRd
  <2>3. IsFiniteSet(B \cup {r})  BY FS_AddElement DEF FewReads
  <2>4. FewReads'  BY <2>2, <2>3, FS_Subset DEF FewReads
  <2>. QED BY <2>1, <2>4
<1>5. ASSUME NEW r \in Readers, Late(mem, seen, todo)!EndRd(r)  PROVE T' /\ FewReads' /\ U
  <2>1. PICK k \in 1..Len(seen[r]) : rd' = [rd EXCEPT ![r] = seen[r][k]]
    BY <1>5 DEF Late!EndRd
  <2>2. seen[r][k] \in MemVals  OBVIOUS
  <2>3. T' /\ U  BY <1>5, <2>1, <2>2 DEF Late!EndRd
  <2>4. B' \subseteq B  BY <2>1, <2>2
  <2>5. FewReads'  BY <2>4, FS_Subset DEF FewReads
  <2>. QED BY <2>3, <2>5
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Late!Next

LEMMA LateInvariant ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
  PROVE  Late(mem, seen, todo)!Spec
           => /\ []LateInv(mem, seen) /\ []FewReads /\ [][LateEnd(seen)]_<<rd, seen>>
<1>1. Late(mem, seen, todo)!Init => LateInv(mem, seen) /\ FewReads
  <2>1. [j \in Writers |-> InitVal] \in MemVals  BY Assump DEF Params, MemVals
  <2>2. {i \in Readers : rd[i] = Busy} = {} => FewReads  BY FS_EmptySet DEF FewReads
  <2>. QED BY <2>1, <2>2, Assump DEF Params, LateInv, Late!Init, Late!InitMem
<1>. QED BY <1>1, LateStep, PTL DEF Late!Spec

LEMMA ProphecyExists ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
  PROVE  Late(mem, seen, todo)!Spec => \EE p : P!Prophecy(<<rd, seen>>, p)
<1>1. P!Possible(<<rd, seen>>) => \EE p : P!Prophecy(<<rd, seen>>, p)
  BY P!ProphecyExists, AAElim
<1>2. LateInv(mem, seen) /\ [LateEnd(seen)]_<<rd, seen>>
        => [P!PossibleNext(<<rd, seen>>)]_<<rd, seen>>
  <2>1. LateInv(mem, seen) => \A i \in Readers : 1..Len(seen[i]) \subseteq Pos
    BY DEF LateInv, Pos
  <2>. QED BY <2>1 DEF LateEnd, P!PossibleNext
<1>3. P!PossibleInit  BY DEF P!PossibleInit, Pos
<1>. QED BY <1>1, <1>2, <1>3, LateInvariant, PTL DEF P!Possible

(* The set of readers to linearize is finite, although Readers may be infinite:*)
(* only finitely many reads are in progress.                                   *)
LEMMA StutterExists ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo, NEW VARIABLE p
  PROVE  Late(mem, seen, todo)!Spec => \EE q : Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
<1>1. Q!Finite(<<rd, wr, mem, seen, todo, p>>)
        => \EE q : Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
  BY Q!StutterSetExists, AAElim
<1>0. \A T : Q!IsFiniteSet(T) <=> IsFiniteSet(T)  BY DEF Q!IsFiniteSet, IsFiniteSet
<1>2. Q!FiniteInit(<<rd, wr, mem, seen, todo, p>>)  BY <1>0, FS_EmptySet DEF Q!FiniteInit
<1>3. LateInv(mem, seen)' /\ FewReads' => Q!FiniteNext(<<rd, wr, mem, seen, todo, p>>)
  <2>. DEFINE New == {i \in Readers : Known(seen', p', i) /\ ~Known(seen, p, i)}
  <2>1. LateInv(mem, seen)' => New \subseteq {i \in Readers : rd'[i] = Busy}
    BY DEF LateInv, Known
  <2>2. LateInv(mem, seen)' /\ FewReads' => IsFiniteSet(New)
    BY <2>1, FS_Subset DEF FewReads
  <2>. HIDE DEF New
  <2>3. Q!FiniteNext(<<rd, wr, mem, seen, todo, p>>) <=> Q!IsFiniteSet(New)  BY DEF Q!FiniteNext, New
  <2>. QED BY <1>0, <2>2, <2>3
<1>. QED BY <1>1, <1>2, <1>3, LateInvariant, PTL DEF Q!Finite, Q!FiniteInit, Q!FiniteNext

THEOREM LateImplementsLin == LateSpec => LinSpec
<1>1. SUFFICES ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
                      Late(mem, seen, todo)!Spec
               PROVE  LinSpec
  BY EEElim
<1>2. \EE p : P!Prophecy(<<rd, seen>>, p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(<<rd, seen>>, p)
               PROVE  LinSpec
  BY <1>2, EEElim
<1>4. \EE q : Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)  BY <1>1, StutterExists, PTL
<1>5. SUFFICES ASSUME NEW VARIABLE q, Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
               PROVE  LinSpec
  BY <1>4, EEElim
<1>6. \EE out : [](out = outBar(seen, p, q))       (* a variable equal to outBar *)
  <2>1. ASSUME NEW VARIABLE out
        PROVE  [](out = outBar(seen, p, q)) => [](out = outBar(seen, p, q))  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>7. SUFFICES ASSUME NEW VARIABLE out, [](out = outBar(seen, p, q))
               PROVE  LinSpec
  BY <1>6, EEElim
<1>8. Lin(mem, out, todo)!Spec  BY <1>1, <1>3, <1>5, <1>7, Refinement, PTL
<1>. QED BY <1>8, EEIntro
================================================================================
