------------------------------- MODULE SnapStep1 -------------------------------
(* The snapshot, first half.  SnapAlgo implements SnapLate: HISTORY variable.  *)
(*                                                                             *)
(*    (\EE imem, num, scan1, scan2 : Algo(imem, num, scan1, scan2)!Spec)       *)
(*          =>  \EE mem, seen, todo : Late(mem, seen, todo)!Spec               *)
(*                                                                             *)
(* mem and todo are functions of the state of the algorithm.  seen is not: it  *)
(* is the sequence of all the values of the memory since a read began, and the *)
(* algorithm only keeps what the reader has read.  The history variable h[i]   *)
(* is the sequence of the values of imem since the last BeginRd(i).  It keeps  *)
(* the numbers of the writes as well as the values.  Only the values go to     *)
(* seen, but the numbers are needed to prove the algorithm correct.            *)
(*                                                                             *)
(* Why the algorithm is correct (invariant ScanInv).  Let c be the moment when *)
(* the first scan was complete.  For every register j, the pair found by the   *)
(* first scan is at most as recent as h[i][c][j], and the pair found by the    *)
(* second scan is at least as recent.  If the two are equal, h[i][c] is what   *)
(* the reader returns: the memory had exactly this value, at moment c.         *)
EXTENDS Integers, Sequences, SequenceTheorems, TLAPS
CONSTANTS Readers, Writers, RegVals, InitVal, Busy, Idle, NotRead

MemVals  == [Writers -> RegVals]
Cells    == RegVals \X Nat
IMemVals == [Writers -> Cells]
Params == /\ InitVal \in RegVals /\ Busy \notin MemVals
          /\ Idle \notin RegVals /\ NotRead \notin Cells
ASSUME Assump == Params
VARIABLES rd, wr

Algo(imem, num, scan1, scan2) == INSTANCE SnapAlgo
Late(mem, seen, todo)         == INSTANCE SnapLate
AlgoSpec == \EE imem, num, scan1, scan2 : Algo(imem, num, scan1, scan2)!Spec
LateSpec == \EE mem, seen, todo : Late(mem, seen, todo)!Spec

H == INSTANCE AuxHistory WITH           \* u, w: values of <<rd, imem>>
       Init   <- LAMBDA u : [i \in Readers |-> << >>],
       Update <- LAMBDA u, w, h :
              [i \in Readers |-> IF w[1][i] # Busy THEN << >>
                                 ELSE IF u[1][i] # Busy THEN <<w[2]>>
                                 ELSE IF w[2] # u[2] THEN Append(h[i], w[2]) ELSE h[i]]

(* The refinement mapping *)
MemOf(m)       == [j \in Writers |-> m[j][1]]
Map(s)         == [k \in 1..Len(s) |-> MemOf(s[k])]
seenBar(h)     == [i \in Readers |-> Map(h[i])]
todoBar(imem, num) ==
  [j \in Writers |-> IF wr[j] = Idle \/ imem[j][2] = num[j] THEN Idle ELSE wr[j]]
--------------------------------------------------------------------------------
LEMMA MapFacts ==
  /\ Map(<< >>) = << >>
  /\ \A s \in Seq(IMemVals) : /\ Len(Map(s)) = Len(s)
                              /\ \A k \in 1..Len(s) : Map(s)[k] = MemOf(s[k])
  /\ \A a \in IMemVals : Map(<<a>>) = <<MemOf(a)>>
  /\ \A s \in Seq(IMemVals), a \in IMemVals : Map(Append(s, a)) = Append(Map(s), MemOf(a))
<1>. DEFINE M(s) == [k \in 1..Len(s) |-> MemOf(s[k])]
<1>1. ASSUME NEW s \in Seq(IMemVals)
      PROVE  Len(M(s)) = Len(s) /\ \A k \in 1..Len(s) : M(s)[k] = MemOf(s[k])
  OBVIOUS
<1>2. M(<< >>) = << >>
  <2>1. M(<< >>) \in Seq(IMemVals) /\ Len(M(<< >>)) = 0  OBVIOUS
  <2>. QED BY <2>1, EmptySeq
<1>3. ASSUME NEW a \in IMemVals PROVE M(<<a>>) = <<MemOf(a)>>
  <2>. HIDE DEF MemOf
  <2>. QED OBVIOUS
<1>4. ASSUME NEW s \in Seq(IMemVals), NEW a \in IMemVals
      PROVE  M(Append(s, a)) = Append(M(s), MemOf(a))
  <2>. DEFINE L == Len(s)
  <2>1. L \in Nat /\ Len(Append(s, a)) = L + 1  OBVIOUS
  <2>4. M(s) \in Seq({MemOf(b) : b \in IMemVals}) /\ Len(M(s)) = L
    BY <1>1
  <2>2. Append(M(s), MemOf(a)) = [k \in 1..(L+1) |-> IF k = L+1 THEN MemOf(a) ELSE M(s)[k]]
    <3>. HIDE DEF M, MemOf
    <3>. QED BY <2>1, <2>4
  <2>3. \A k \in 1..(L+1) : Append(s, a)[k] = IF k = L+1 THEN a ELSE s[k]  OBVIOUS
  <2>. QED BY <2>1, <2>2, <2>3
<1>. QED BY <1>1, <1>2, <1>3, <1>4 DEF Map
--------------------------------------------------------------------------------
(* a is the same write as b, or an earlier one: a partial order on Cells       *)
Old(a, b) == a[2] =< b[2] /\ (a[2] = b[2] => a = b)

LEMMA OldFacts == /\ \A a \in Cells : Old(a, a)
                  /\ \A a, b \in Cells : Old(a, b) /\ Old(b, a) => a = b
                  /\ \A a, b, c \in Cells : Old(a, b) /\ Old(b, c) => Old(a, c)
BY DEF Old, Cells

TypeInv(imem, num, scan1, scan2, h) ==
  /\ rd \in [Readers -> MemVals \cup {Busy}]
  /\ wr \in [Writers -> RegVals \cup {Idle}]
  /\ imem \in IMemVals
  /\ num \in [Writers -> Nat]
  /\ \A j \in Writers : imem[j][2] =< num[j]
  /\ scan1 \in [Readers -> [Writers -> Cells \cup {NotRead}]]
  /\ scan2 \in [Readers -> [Writers -> Cells \cup {NotRead}]]
  /\ h \in [Readers -> Seq(IMemVals)]

(* c is the moment when the first scan was complete, or any moment before that *)
Cut(s1, s2, hi, c) ==
  /\ \A j \in Writers : s1[j] # NotRead => Old(s1[j], hi[c][j])
  /\ \A j \in Writers : s2[j] # NotRead => Old(hi[c][j], s2[j])
ReadInv(rdi, s1, s2, hi, m) ==
  IF rdi # Busy
    THEN hi = << >> /\ \A j \in Writers : s1[j] = NotRead /\ s2[j] = NotRead
    ELSE /\ hi # << >> /\ hi[Len(hi)] = m
         /\ \A k \in 1..Len(hi), j \in Writers : Old(hi[k][j], m[j])
         /\ (\E j \in Writers : s2[j] # NotRead) => \A j \in Writers : s1[j] # NotRead
         /\ \E c \in 1..Len(hi) : Cut(s1, s2, hi, c)
ScanInv(imem, scan1, scan2, h) ==
  \A i \in Readers : ReadInv(rd[i], scan1[i], scan2[i], h[i], imem)

Typed(s1, s2, hi, m) == /\ s1 \in [Writers -> Cells \cup {NotRead}]
                        /\ s2 \in [Writers -> Cells \cup {NotRead}]
                        /\ hi \in Seq(IMemVals) /\ m \in IMemVals

(* One lemma for every kind of step, about one reader; no variable is involved *)
LEMMA ReadWrite ==                                  \* a write during the read
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, NEW m2 \in IMemVals, Typed(s1, s2, hi, m),
         ReadInv(Busy, s1, s2, hi, m), \A j \in Writers : Old(m[j], m2[j])
  PROVE  ReadInv(Busy, s1, s2, Append(hi, m2), m2)
<1>. DEFINE L == Len(hi)
            g == Append(hi, m2)
<1>1. L \in Nat /\ Len(g) = L + 1 /\ g[L+1] = m2 /\ \A k \in 1..L : g[k] = hi[k]
  BY DEF Typed
<1>2. ASSUME NEW k \in 1..(L+1), NEW j \in Writers PROVE Old(g[k][j], m2[j])
  <2>1. CASE k = L+1  BY <1>1, <2>1, OldFacts DEF IMemVals
  <2>2. CASE k \in 1..L
    <3>1. hi[k][j] \in Cells /\ m[j] \in Cells /\ m2[j] \in Cells
      BY <2>2 DEF Typed, IMemVals
    <3>. QED BY <1>1, <2>2, <3>1, OldFacts DEF ReadInv
  <2>. QED BY <1>1, <2>1, <2>2
<1>3. PICK c \in 1..L : Cut(s1, s2, hi, c)  BY DEF ReadInv
<1>4. c \in 1..(L+1) /\ Cut(s1, s2, g, c)  BY <1>1, <1>3 DEF Cut
<1>5. g # << >>  BY DEF Typed
<1>. HIDE DEF g, L
<1>. QED BY <1>1, <1>2, <1>4, <1>5 DEF ReadInv, g, L

LEMMA ReadBegin ==
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, NEW r, Typed(s1, s2, hi, m), r # Busy,
         ReadInv(r, s1, s2, hi, m)
  PROVE  ReadInv(Busy, s1, s2, <<m>>, m)
BY OldFacts DEF ReadInv, Cut, Typed, IMemVals

LEMMA ReadOne ==                                    \* a step of the first scan
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, Typed(s1, s2, hi, m),
         ReadInv(Busy, s1, s2, hi, m), NEW j \in Writers, s1[j] = NotRead
  PROVE  ReadInv(Busy, [s1 EXCEPT ![j] = m[j]], s2, hi, m)
<1>1. Len(hi) \in 1..Len(hi) /\ hi[Len(hi)] = m  BY DEF ReadInv, Typed
<1>2. \A k \in Writers : s2[k] = NotRead  BY DEF ReadInv
<1>3. PICK c \in 1..Len(hi) : Cut(s1, s2, hi, c)  BY DEF ReadInv
<1>4. ASSUME NEW k \in Writers, s1[k] # NotRead PROVE Old(s1[k], m[k])
  <2>1. s1[k] \in Cells /\ hi[c][k] \in Cells /\ m[k] \in Cells
    BY <1>4 DEF Typed, IMemVals
  <2>2. Old(s1[k], hi[c][k]) /\ Old(hi[c][k], m[k])  BY <1>3, <1>4 DEF Cut, ReadInv
  <2>. QED BY <2>1, <2>2, OldFacts
<1>5. Old(m[j], m[j])  BY OldFacts DEF Typed, IMemVals
<1>6. Cut([s1 EXCEPT ![j] = m[j]], s2, hi, Len(hi))
  BY <1>1, <1>2, <1>4, <1>5 DEF Cut, Typed
<1>. QED BY <1>1, <1>2, <1>6 DEF ReadInv

LEMMA ReadTwo ==                                    \* a step of the second scan
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, Typed(s1, s2, hi, m),
         ReadInv(Busy, s1, s2, hi, m), NEW j \in Writers,
         \A k \in Writers : s1[k] # NotRead
  PROVE  ReadInv(Busy, s1, [s2 EXCEPT ![j] = m[j]], hi, m)
<1>1. PICK c \in 1..Len(hi) : Cut(s1, s2, hi, c)  BY DEF ReadInv
<1>2. Cut(s1, [s2 EXCEPT ![j] = m[j]], hi, c)  BY <1>1 DEF Cut, Typed, ReadInv
<1>. QED BY <1>2 DEF ReadInv

LEMMA ReadAgain ==                                  \* the two scans are different
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, Typed(s1, s2, hi, m), ReadInv(Busy, s1, s2, hi, m)
  PROVE  ReadInv(Busy, [j \in Writers |-> NotRead], [j \in Writers |-> NotRead], hi, m)
BY DEF ReadInv, Cut

LEMMA ReadSuccess ==                                \* the two scans are equal
  ASSUME NEW s1, NEW s2, NEW hi, NEW m, Typed(s1, s2, hi, m), ReadInv(Busy, s1, s2, hi, m),
         \A j \in Writers : s1[j] # NotRead, s1 = s2
  PROVE  \E c \in 1..Len(hi) : hi[c] = s1
<1>1. PICK c \in 1..Len(hi) : Cut(s1, s2, hi, c)  BY DEF ReadInv
<1>2. hi[c] \in IMemVals  BY DEF Typed
<1>3. \A j \in Writers : hi[c][j] = s1[j]
  <2>1. ASSUME NEW j \in Writers PROVE hi[c][j] = s1[j]
    <3>1. s1[j] \in Cells /\ hi[c][j] \in Cells  BY <1>2 DEF Typed, IMemVals
    <3>. QED BY <1>1, <3>1, OldFacts DEF Cut
  <2>. QED BY <2>1
<1>. QED BY <1>2, <1>3 DEF Typed, IMemVals
--------------------------------------------------------------------------------
(* What a step does to h *)
StepH(imem, h) ==
  h' = [i \in Readers |-> IF rd'[i] # Busy THEN << >>
                          ELSE IF rd[i] # Busy THEN <<imem'>>
                          ELSE IF imem' # imem THEN Append(h[i], imem') ELSE h[i]]

LEMMA Step ==
  ASSUME NEW VARIABLE imem, NEW VARIABLE num, NEW VARIABLE scan1, NEW VARIABLE scan2,
         NEW VARIABLE h, NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
  PROVE  /\ TypeInv(imem, num, scan1, scan2, h) /\ ScanInv(imem, scan1, scan2, h)
         /\ [Algo(imem, num, scan1, scan2)!Next]_(Algo(imem, num, scan1, scan2)!vars)
         /\ [H!HistoryNext(<<rd, imem>>, h)]_<<h, <<rd, imem>>>>
         /\ mem = MemOf(imem) /\ seen = seenBar(h) /\ todo = todoBar(imem, num)
         /\ (mem = MemOf(imem) /\ seen = seenBar(h) /\ todo = todoBar(imem, num))'
         => /\ TypeInv(imem, num, scan1, scan2, h)'
            /\ ScanInv(imem, scan1, scan2, h)'
            /\ [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars)
<1>. USE Assump DEF Params
<1>. DEFINE TI == TypeInv(imem, num, scan1, scan2, h)
            SI == ScanInv(imem, scan1, scan2, h)
            LN == [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars)
            Map1 == mem = MemOf(imem) /\ seen = seenBar(h) /\ todo = todoBar(imem, num)
            Ty(i) == Typed(scan1[i], scan2[i], h[i], imem)
<1>. SUFFICES ASSUME TI, SI, Map1, Map1',
               [Algo(imem, num, scan1, scan2)!Next]_(Algo(imem, num, scan1, scan2)!vars),
               [H!HistoryNext(<<rd, imem>>, h)]_<<h, <<rd, imem>>>>
             PROVE  TI' /\ SI' /\ LN
  OBVIOUS
<1>0. \A i \in Readers : Ty(i)  BY DEF TypeInv, Typed
<1>p. h = [i \in Readers |-> h[i]] /\ \A i \in Readers : (h[i] = << >>) <=> (rd[i] # Busy)
  BY DEF TypeInv, ScanInv, ReadInv
<1>s. StepH(imem, h)
  <2>1. CASE UNCHANGED <<h, <<rd, imem>>>>  BY <1>p, <2>1 DEF StepH
  <2>2. CASE H!HistoryNext(<<rd, imem>>, h)  BY <2>2 DEF H!HistoryNext, StepH
  <2>. QED BY <2>1, <2>2
<1>q. ASSUME UNCHANGED <<rd, imem>> PROVE h' = h  BY <1>p, <1>q, <1>s DEF StepH
<1>1. CASE UNCHANGED Algo(imem, num, scan1, scan2)!vars
  <2>1. UNCHANGED <<rd, wr, imem, num, scan1, scan2, h>>  BY <1>1, <1>q DEF Algo!vars
  <2>2. TI' /\ SI'
    <3>1. TI'  BY <2>1 DEF TypeInv
    <3>2. SI'  BY <2>1 DEF ScanInv
    <3>. QED BY <3>1, <3>2
  <2>3. UNCHANGED <<mem, seen, todo>>  BY <2>1 DEF MemOf, seenBar, todoBar
  <2>. QED BY <2>1, <2>2, <2>3 DEF Late!vars
<1>2. ASSUME NEW j \in Writers, NEW v \in RegVals, Algo(imem, num, scan1, scan2)!BeginWr(j, v)
      PROVE  TI' /\ SI' /\ LN
  <2>1. UNCHANGED <<rd, imem, scan1, scan2, h>>  BY <1>2, <1>q DEF Algo!BeginWr
  <2>2. TI'
    <3>1. wr' = [wr EXCEPT ![j] = v] /\ num' = [num EXCEPT ![j] = num[j] + 1]
      BY <1>2 DEF Algo!BeginWr
    <3>2. \A k \in Writers : imem[k][2] \in Nat /\ imem[k][2] =< num[k]
      BY DEF TypeInv, IMemVals, Cells
    <3>3. \A k \in Writers : num'[k] \in Nat /\ num[k] =< num'[k]  BY <3>1 DEF TypeInv
    <3>. QED BY <2>1, <3>1, <3>2, <3>3 DEF TypeInv
  <2>3. SI'  BY <2>1 DEF ScanInv
  <2>4. mem' = mem /\ seen' = seen  BY <2>1 DEF MemOf, seenBar
  <2>5. todo' = [todo EXCEPT ![j] = v]
    <3>1. wr' = [wr EXCEPT ![j] = v] /\ num' = [num EXCEPT ![j] = num[j] + 1] /\ v # Idle
      BY <1>2 DEF Algo!BeginWr
    <3>2. imem[j][2] \in Nat /\ num[j] \in Nat /\ imem[j][2] # num[j] + 1
      BY DEF TypeInv, IMemVals, Cells
    <3>3. wr \in [Writers -> RegVals \cup {Idle}] /\ num \in [Writers -> Nat]  BY DEF TypeInv
    <3>. QED BY <2>1, <3>1, <3>2, <3>3 DEF todoBar
  <2>6. Late(mem, seen, todo)!BeginWr(j, v)
    BY <1>2, <2>1, <2>4, <2>5 DEF Late!BeginWr, Algo!BeginWr
  <2>. QED BY <2>2, <2>3, <2>6 DEF Late!Next
<1>3. ASSUME NEW j \in Writers, Algo(imem, num, scan1, scan2)!DoWr(j)
      PROVE  TI' /\ SI' /\ LN
  <2>1. UNCHANGED <<rd, wr, num, scan1, scan2>>  BY <1>3 DEF Algo!DoWr
  <2>2. /\ imem' \in IMemVals /\ imem' # imem
        /\ \A k \in Writers : Old(imem[k], imem'[k]) /\ imem'[k][2] =< num[k]
    BY <1>3 DEF Algo!DoWr, TypeInv, IMemVals, Cells, Old
  <2>3. h' = [i \in Readers |-> IF rd[i] # Busy THEN << >> ELSE Append(h[i], imem')]
    BY <1>s, <2>1, <2>2 DEF StepH
  <2>4. TI'
    <3>1. h' \in [Readers -> Seq(IMemVals)]  BY <2>2, <2>3 DEF TypeInv
    <3>. QED BY <2>1, <2>2, <3>1 DEF TypeInv
  <2>5. SI'
    <3>1. ASSUME NEW i \in Readers
          PROVE  ReadInv(rd[i], scan1[i], scan2[i], h'[i], imem')
      <4>1. CASE rd[i] = Busy
        <5>1. ReadInv(Busy, scan1[i], scan2[i], h[i], imem)  BY <4>1 DEF ScanInv
        <5>2. h'[i] = Append(h[i], imem')  BY <2>3, <4>1
        <5>. QED BY <1>0, <2>2, <4>1, <5>1, <5>2, ReadWrite
      <4>2. CASE rd[i] # Busy  BY <2>3, <4>2 DEF ScanInv, ReadInv
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <2>1, <3>1 DEF ScanInv
  <2>6. mem' = [mem EXCEPT ![j] = wr[j]]
    BY <1>3 DEF MemOf, Algo!DoWr, TypeInv, IMemVals, Cells
  <2>7. todo[j] = wr[j] /\ todo' = [todo EXCEPT ![j] = Idle]
    BY <1>3 DEF todoBar, Algo!DoWr, TypeInv, IMemVals, Cells
  <2>8. seen' = [i \in Readers |-> IF rd[i] = Busy THEN Append(seen[i], mem') ELSE << >>]
    <3>1. ASSUME NEW i \in Readers
          PROVE  Map(h'[i]) = IF rd[i] = Busy THEN Append(Map(h[i]), MemOf(imem')) ELSE << >>
      BY <2>2, <2>3, MapFacts DEF TypeInv
    <3>. QED BY <3>1 DEF seenBar
  <2>9. Late(mem, seen, todo)!DoWr(j)
    BY <1>3, <2>1, <2>6, <2>7, <2>8 DEF Late!DoWr, Algo!DoWr
  <2>. QED BY <2>4, <2>5, <2>9 DEF Late!Next
<1>4. ASSUME NEW j \in Writers, Algo(imem, num, scan1, scan2)!EndWr(j)
      PROVE  TI' /\ SI' /\ LN
  <2>1. UNCHANGED <<rd, imem, num, scan1, scan2, h>>  BY <1>4, <1>q DEF Algo!EndWr
  <2>2. TI'  BY <1>4, <2>1 DEF TypeInv, Algo!EndWr
  <2>3. SI'  BY <2>1 DEF ScanInv
  <2>4. mem' = mem /\ seen' = seen  BY <2>1 DEF MemOf, seenBar
  <2>5. todo[j] = Idle /\ todo' = todo
    BY <1>4, <2>1 DEF todoBar, Algo!EndWr, TypeInv
  <2>6. Late(mem, seen, todo)!EndWr(j)
    BY <1>4, <2>1, <2>4, <2>5 DEF Late!EndWr, Algo!EndWr
  <2>. QED BY <2>2, <2>3, <2>6 DEF Late!Next
<1>5. ASSUME NEW i \in Readers, Algo(imem, num, scan1, scan2)!BeginRd(i)
      PROVE  TI' /\ SI' /\ LN
  <2>1. UNCHANGED <<wr, imem, num, scan1, scan2>> /\ rd[i] # Busy
        /\ rd' = [rd EXCEPT ![i] = Busy]
    BY <1>5 DEF Algo!BeginRd
  <2>2. rd'[i] = Busy /\ \A k \in Readers \ {i} : rd'[k] = rd[k]
    BY <2>1 DEF TypeInv
  <2>3. h' = [h EXCEPT ![i] = <<imem>>]
    <3>1. \A k \in Readers : (h[k] = << >>) <=> (rd[k] # Busy)  BY DEF ScanInv, ReadInv
    <3>. QED BY <1>s, <2>1, <2>2, <3>1 DEF StepH, TypeInv
  <2>4. TI'  BY <2>1, <2>3 DEF TypeInv
  <2>5. SI'
    <3>1. ASSUME NEW k \in Readers
          PROVE  ReadInv(rd'[k], scan1[k], scan2[k], h'[k], imem)
      <4>1. CASE k = i
        <5>1. ReadInv(rd[i], scan1[i], scan2[i], h[i], imem)  BY DEF ScanInv
        <5>2. h'[i] = <<imem>>  BY <2>3 DEF TypeInv
        <5>. QED BY <1>0, <2>1, <2>2, <4>1, <5>1, <5>2, ReadBegin
      <4>2. CASE k # i  BY <2>2, <2>3, <4>2 DEF ScanInv, TypeInv
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <2>1, <3>1 DEF ScanInv
  <2>6. mem' = mem /\ todo' = todo  BY <2>1 DEF MemOf, todoBar
  <2>7. seen' = [seen EXCEPT ![i] = <<mem>>]
    <3>1. Map(<<imem>>) = <<MemOf(imem)>>  BY MapFacts DEF TypeInv
    <3>. QED BY <2>3, <3>1 DEF seenBar, TypeInv
  <2>8. Late(mem, seen, todo)!BeginRd(i)
    BY <2>1, <2>6, <2>7 DEF Late!BeginRd
  <2>. QED BY <2>4, <2>5, <2>8 DEF Late!Next
<1>6. ASSUME NEW i \in Readers, NEW j \in Writers, Algo(imem, num, scan1, scan2)!Rd1(i, j)
      PROVE  TI' /\ SI' /\ LN
  <2>1. UNCHANGED <<rd, wr, imem, num, scan2, h>> /\ rd[i] = Busy /\ scan1[i][j] = NotRead
        /\ scan1' = [scan1 EXCEPT ![i][j] = imem[j]]
    BY <1>6, <1>q DEF Algo!Rd1
  <2>2. scan1'[i] = [scan1[i] EXCEPT ![j] = imem[j]]
        /\ \A k \in Readers \ {i} : scan1'[k] = scan1[k]
    BY <2>1 DEF TypeInv
  <2>3. TI'  BY <2>1 DEF TypeInv, IMemVals
  <2>4. ReadInv(Busy, scan1'[i], scan2[i], h[i], imem)
    BY <1>0, <2>1, <2>2, ReadOne DEF ScanInv
  <2>5. SI'  BY <2>1, <2>2, <2>4 DEF ScanInv
  <2>6. UNCHANGED <<mem, seen, todo>>  BY <2>1 DEF MemOf, seenBar, todoBar
  <2>. QED BY <2>1, <2>3, <2>5, <2>6 DEF Late!vars
<1>7. ASSUME NEW i \in Readers, NEW j \in Writers, Algo(imem, num, scan1, scan2)!Rd2(i, j)
      PROVE  TI' /\ SI' /\ LN
  <2>1. UNCHANGED <<rd, wr, imem, num, scan1, h>> /\ rd[i] = Busy
        /\ (\A k \in Writers : scan1[i][k] # NotRead)
        /\ scan2' = [scan2 EXCEPT ![i][j] = imem[j]]
    BY <1>7, <1>q DEF Algo!Rd2, Algo!Complete
  <2>2. scan2'[i] = [scan2[i] EXCEPT ![j] = imem[j]]
        /\ \A k \in Readers \ {i} : scan2'[k] = scan2[k]
    BY <2>1 DEF TypeInv
  <2>3. TI'  BY <2>1 DEF TypeInv, IMemVals
  <2>4. ReadInv(Busy, scan1[i], scan2'[i], h[i], imem)
    BY <1>0, <2>1, <2>2, ReadTwo DEF ScanInv
  <2>5. SI'  BY <2>1, <2>2, <2>4 DEF ScanInv
  <2>6. UNCHANGED <<mem, seen, todo>>  BY <2>1 DEF MemOf, seenBar, todoBar
  <2>. QED BY <2>1, <2>3, <2>5, <2>6 DEF Late!vars
<1>8. ASSUME NEW i \in Readers, Algo(imem, num, scan1, scan2)!TryEnd(i)
      PROVE  TI' /\ SI' /\ LN
  <2>. DEFINE None == [j \in Writers |-> NotRead]
  <2>1. UNCHANGED <<wr, imem, num>> /\ rd[i] = Busy
        /\ (\A j \in Writers : scan1[i][j] # NotRead)
        /\ scan1' = [scan1 EXCEPT ![i] = None] /\ scan2' = [scan2 EXCEPT ![i] = None]
    BY <1>8 DEF Algo!TryEnd, Algo!Complete
  <2>2. /\ scan1'[i] = None /\ scan2'[i] = None
        /\ \A k \in Readers \ {i} : scan1'[k] = scan1[k] /\ scan2'[k] = scan2[k]
    BY <2>1 DEF TypeInv
  <2>3. ReadInv(Busy, scan1[i], scan2[i], h[i], imem)  BY <2>1 DEF ScanInv
  <2>4. mem' = mem /\ todo' = todo  BY <2>1 DEF MemOf, todoBar
  <2>5. CASE scan1[i] # scan2[i]                      \* the reader starts again
    <3>1. rd' = rd /\ h' = h  BY <1>8, <2>1, <2>5, <1>q DEF Algo!TryEnd
    <3>2. TI'  BY <2>1, <3>1 DEF TypeInv
    <3>3. ReadInv(Busy, scan1'[i], scan2'[i], h[i], imem)
      BY <1>0, <2>2, <2>3, ReadAgain
    <3>4. SI'  BY <2>1, <2>2, <3>1, <3>3 DEF ScanInv
    <3>5. seen' = seen  BY <3>1 DEF seenBar
    <3>. QED BY <2>1, <2>4, <3>1, <3>2, <3>4, <3>5 DEF Late!vars
  <2>6. CASE scan1[i] = scan2[i]                      \* the read ends
    <3>1. PICK c \in 1..Len(h[i]) : h[i][c] = scan1[i]
      BY <1>0, <2>1, <2>3, <2>6, ReadSuccess
    <3>2. rd' = [rd EXCEPT ![i] = MemOf(h[i][c])]
      BY <1>8, <2>6, <3>1 DEF Algo!TryEnd, MemOf
    <3>3. MemOf(h[i][c]) \in MemVals  BY <3>1 DEF MemOf, TypeInv, IMemVals, MemVals, Cells
    <3>4. h' = [h EXCEPT ![i] = << >>]
      <4>1. \A k \in Readers : (h[k] = << >>) <=> (rd[k] # Busy)  BY DEF ScanInv, ReadInv
      <4>2. rd'[i] # Busy /\ \A k \in Readers \ {i} : rd'[k] = rd[k]
        BY <3>2, <3>3 DEF TypeInv
      <4>. QED BY <1>s, <2>1, <4>1, <4>2 DEF StepH, TypeInv
    <3>5. TI'  BY <2>1, <3>2, <3>3, <3>4 DEF TypeInv
    <3>6. SI'
      <4>1. ReadInv(rd'[i], scan1'[i], scan2'[i], h'[i], imem)
        BY <2>2, <3>2, <3>3, <3>4 DEF ReadInv, TypeInv
      <4>2. \A k \in Readers \ {i} : rd'[k] = rd[k] /\ h'[k] = h[k]
        BY <3>2, <3>4 DEF TypeInv
      <4>. QED BY <2>1, <2>2, <4>1, <4>2 DEF ScanInv
    <3>7. seen' = [seen EXCEPT ![i] = << >>]
      BY <3>4, MapFacts DEF seenBar, TypeInv
    <3>8. c \in 1..Len(seen[i]) /\ seen[i][c] = MemOf(h[i][c])
      BY MapFacts DEF seenBar, TypeInv
    <3>9. Late(mem, seen, todo)!EndRd(i)
      BY <2>1, <2>4, <3>2, <3>7, <3>8 DEF Late!EndRd
    <3>. QED BY <3>5, <3>6, <3>9 DEF Late!Next
  <2>. QED BY <2>5, <2>6
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF Algo!Next
--------------------------------------------------------------------------------
LEMMA Start ==
  ASSUME NEW VARIABLE imem, NEW VARIABLE num, NEW VARIABLE scan1, NEW VARIABLE scan2,
         NEW VARIABLE h, NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         Algo(imem, num, scan1, scan2)!Init, H!HistoryInit(<<rd, imem>>, h),
         mem = MemOf(imem) /\ seen = seenBar(h) /\ todo = todoBar(imem, num)
  PROVE  /\ TypeInv(imem, num, scan1, scan2, h) /\ ScanInv(imem, scan1, scan2, h)
         /\ Late(mem, seen, todo)!Init
<1>. USE Assump DEF Params, Algo!Init, H!HistoryInit
<1>1. InitVal \in RegVals /\ [j \in Writers |-> InitVal] \in MemVals  BY DEF MemVals
<1>2. TypeInv(imem, num, scan1, scan2, h)
  <2>1. rd \in [Readers -> MemVals \cup {Busy}]  BY <1>1 DEF Algo!InitMem
  <2>2. imem \in IMemVals /\ \A j \in Writers : imem[j][2] =< num[j]
    BY <1>1 DEF IMemVals, Cells
  <2>. QED BY <2>1, <2>2 DEF TypeInv
<1>3. ScanInv(imem, scan1, scan2, h)  BY <1>1 DEF ScanInv, ReadInv, Algo!InitMem
<1>4. mem = [j \in Writers |-> InitVal]  BY DEF MemOf
<1>5. seen = [i \in Readers |-> << >>]  BY MapFacts DEF seenBar
<1>6. todo = [j \in Writers |-> Idle]  BY DEF todoBar
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6 DEF Late!Init, Late!InitMem, Algo!InitMem

LEMMA Refinement ==
  ASSUME NEW VARIABLE imem, NEW VARIABLE num, NEW VARIABLE scan1, NEW VARIABLE scan2,
         NEW VARIABLE h, NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
  PROVE  /\ Algo(imem, num, scan1, scan2)!Spec /\ H!History(<<rd, imem>>, h)
         /\ [](mem = MemOf(imem)) /\ [](seen = seenBar(h)) /\ [](todo = todoBar(imem, num))
         => Late(mem, seen, todo)!Spec
<1>. DEFINE M == mem = MemOf(imem) /\ seen = seenBar(h) /\ todo = todoBar(imem, num)
<1>1. Algo(imem, num, scan1, scan2)!Init /\ H!HistoryInit(<<rd, imem>>, h) /\ M
        => /\ TypeInv(imem, num, scan1, scan2, h) /\ ScanInv(imem, scan1, scan2, h)
           /\ Late(mem, seen, todo)!Init
  BY Start
<1>. QED BY <1>1, Step, PTL DEF Algo!Spec, Late!Spec, H!History, H!HistoryNext
--------------------------------------------------------------------------------
THEOREM AlgoImplementsLate == AlgoSpec => LateSpec
<1>1. SUFFICES ASSUME NEW VARIABLE imem, NEW VARIABLE num, NEW VARIABLE scan1,
                      NEW VARIABLE scan2, Algo(imem, num, scan1, scan2)!Spec
               PROVE  LateSpec
  BY EEElim
<1>2. \EE h : H!History(<<rd, imem>>, h)  BY H!HistoryExists, AAElim
<1>3. SUFFICES ASSUME NEW VARIABLE h, H!History(<<rd, imem>>, h) 
               PROVE  LateSpec
  BY <1>2, EEElim
<1>4. ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
      PROVE  /\ [](mem = MemOf(imem)) /\ [](seen = seenBar(h))
             /\ [](todo = todoBar(imem, num))
             => Late(mem, seen, todo)!Spec
  BY <1>1, <1>3, Refinement, PTL
<1>. QED BY <1>4, EEIntro
================================================================================
