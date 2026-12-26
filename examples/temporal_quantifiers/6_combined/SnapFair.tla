------------------------------- MODULE SnapFair -------------------------------
(* The second half of the snapshot, with fairness.  Read SnapStep2 first.      *)
(*                                                                             *)
(*    (\EE mem, seen, todo : Late(mem, seen, todo)!FairSpec)                   *)
(*          =>  \EE mem, out, todo : Lin(mem, out, todo)!FairSpec              *)
(*                                                                             *)
(* If every read and every write of SnapLate ends, the same holds in SnapSpec. *)
(* The auxiliary variables and the mapping are those of SnapStep2.  The proof  *)
(* is short, because of two facts about each process:                          *)
(*   - when an operation of SnapSpec can go on, so can the one of SnapLate;    *)
(*   - the last step of a read, and the two steps of a write, are the same in  *)
(*     both specifications (SameStep, a conclusion of the lemma Step).         *)
(* The stuttering variable delays the steps of SnapLate, but not for ever:     *)
(* this is the part []<>(q = {}) of its definition.                            *)
EXTENDS SnapStep2

LateFair == \EE mem, seen, todo : Late(mem, seen, todo)!FairSpec
LinFair  == \EE mem, out, todo : Lin(mem, out, todo)!FairSpec

TodoInv(todo) == todo \in [Writers -> RegVals \cup {Idle}]
--------------------------------------------------------------------------------
LEMMA TodoInvariant ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo
  PROVE  Late(mem, seen, todo)!Spec => []TodoInv(todo)
<1>1. Late(mem, seen, todo)!Init => TodoInv(todo)  BY DEF Late!Init, TodoInv
<1>2. TodoInv(todo) /\ [Late(mem, seen, todo)!Next]_(Late(mem, seen, todo)!vars)
        => TodoInv(todo)'
  BY DEF TodoInv, Late!Next, Late!vars, Late!BeginRd, Late!EndRd, Late!BeginWr, Late!DoWr,
         Late!EndWr
<1>. QED BY <1>1, <1>2, PTL DEF Late!Spec

LEMMA ReadFair ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         NEW VARIABLE p, NEW VARIABLE q, NEW VARIABLE out, NEW i
  PROVE  /\ Late(mem, seen, todo)!Spec
         /\ P!Prophecy(<<rd, seen>>, p)
         /\ Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
         /\ [](out = outBar(seen, p, q))
         => (i \in Readers /\ Late(mem, seen, todo)!FairRd(i) => Lin(mem, out, todo)!FairRd(i))
<1>. DEFINE L == Late(mem, seen, todo)!EndRd(i)
            H == Lin(mem, out, todo)!DoRd(i) \/ Lin(mem, out, todo)!EndRd(i)
            lv == Late(mem, seen, todo)!vars
            hv == Lin(mem, out, todo)!vars
<1>1. i \in Readers /\ Inv(mem, seen, todo, p, q) /\ Lin(mem, out, todo)!CanRd(i)
        => Late(mem, seen, todo)!CanRd(i)
  <2>1. Lin(mem, out, todo)!CanRd(i) => rd[i] = Busy
    BY ExpandENABLED DEF Lin!CanRd, Lin!DoRd, Lin!EndRd, Lin!vars
  <2>2. i \in Readers /\ Inv(mem, seen, todo, p, q) /\ rd[i] = Busy
          => Late(mem, seen, todo)!CanRd(i)
    <3>1. i \in Readers /\ Inv(mem, seen, todo, p, q) /\ rd[i] = Busy
            => i \in DOMAIN seen /\ seen[i] # << >> /\ 1 \in 1..Len(seen[i])
      BY DEF Inv, TypeInv, ReadInv
    <3>. QED BY <3>1, ExpandENABLED DEF Late!CanRd, Late!EndRd, Late!vars
  <2>. QED BY <2>1, <2>2
<1>2. /\ i \in Readers /\ Inv(mem, seen, todo, p, q) /\ <<L>>_lv
      /\ UNCHANGED <<rd, wr, mem, seen, todo, p>> \/ SameStep(mem, seen, todo, out)
      => <<H>>_hv
  <2>1. /\ i \in Readers /\ <<L>>_lv
        /\ UNCHANGED <<rd, wr, mem, seen, todo, p>> \/ SameStep(mem, seen, todo, out)
        => Lin(mem, out, todo)!EndRd(i)
    BY DEF SameStep, Late!vars
  <2>2. i \in Readers /\ Inv(mem, seen, todo, p, q) /\ Lin(mem, out, todo)!EndRd(i)
          => rd' # rd
    BY DEF Lin!EndRd, Inv, TypeInv
  <2>. QED BY <2>1, <2>2 DEF Lin!vars
<1>3. /\ Late(mem, seen, todo)!Init /\ P!ProphecyInit(p)
      /\ Q!StutterSetInit(<<rd, wr, mem, seen, todo, p>>, q) /\ out = outBar(seen, p, q)
      => Inv(mem, seen, todo, p, q)
  BY Start
<1>4. i \in Readers => (i \in Readers)'  OBVIOUS
<1>. QED BY <1>1, <1>2, <1>3, <1>4, Step, PTL
         DEF Late!Spec, Late!FairRd, Lin!FairRd, Late!CanRd, Lin!CanRd, P!Prophecy, Q!StutterSet, PStep, QStep

LEMMA WriteFair ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         NEW VARIABLE p, NEW VARIABLE q, NEW VARIABLE out, NEW j
  PROVE  /\ Late(mem, seen, todo)!Spec
         /\ P!Prophecy(<<rd, seen>>, p)
         /\ Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
         /\ [](out = outBar(seen, p, q))
         => (j \in Writers /\ Late(mem, seen, todo)!FairWr(j) => Lin(mem, out, todo)!FairWr(j))
<1>. DEFINE L == Late(mem, seen, todo)!DoWr(j) \/ Late(mem, seen, todo)!EndWr(j)
            H == Lin(mem, out, todo)!DoWr(j) \/ Lin(mem, out, todo)!EndWr(j)
            lv == Late(mem, seen, todo)!vars
            hv == Lin(mem, out, todo)!vars
            T  == j \in Writers /\ Inv(mem, seen, todo, p, q) /\ TodoInv(todo)
<1>1. T /\ Lin(mem, out, todo)!CanWr(j) => Late(mem, seen, todo)!CanWr(j)
  <2>1. Lin(mem, out, todo)!CanWr(j) => wr[j] # Idle /\ (todo[j] = wr[j] \/ todo[j] = Idle)
    BY ExpandENABLED DEF Lin!CanWr, Lin!DoWr, Lin!EndWr, Lin!vars
  <2>2. T /\ wr[j] # Idle /\ todo[j] = wr[j] => Late(mem, seen, todo)!CanWr(j)
    BY ExpandENABLED DEF Late!CanWr, Late!DoWr, Late!EndWr, Late!vars, TodoInv
  <2>3. T /\ wr[j] # Idle /\ todo[j] = Idle => Late(mem, seen, todo)!CanWr(j)
    BY ExpandENABLED DEF Late!CanWr, Late!DoWr, Late!EndWr, Late!vars, Inv, TypeInv
  <2>. QED BY <2>1, <2>2, <2>3
<1>2. /\ T /\ <<L>>_lv
      /\ UNCHANGED <<rd, wr, mem, seen, todo, p>> \/ SameStep(mem, seen, todo, out)
      => <<H>>_hv
  <2>1. /\ T /\ <<L>>_lv
        /\ UNCHANGED <<rd, wr, mem, seen, todo, p>> \/ SameStep(mem, seen, todo, out)
        => H
    BY DEF SameStep, Late!vars
  <2>2. T /\ H => todo' # todo \/ wr' # wr
    BY DEF Lin!DoWr, Lin!EndWr, Inv, TypeInv, TodoInv
  <2>. QED BY <2>1, <2>2 DEF Lin!vars
<1>3. /\ Late(mem, seen, todo)!Init /\ P!ProphecyInit(p)
      /\ Q!StutterSetInit(<<rd, wr, mem, seen, todo, p>>, q) /\ out = outBar(seen, p, q)
      => Inv(mem, seen, todo, p, q)
  BY Start
<1>4. j \in Writers => (j \in Writers)'  OBVIOUS
<1>. QED BY <1>1, <1>2, <1>3, <1>4, Step, TodoInvariant, PTL
         DEF Late!Spec, Late!FairWr, Lin!FairWr, Late!CanWr, Lin!CanWr, P!Prophecy, Q!StutterSet, PStep, QStep

LEMMA FairRefinement ==
  ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
         NEW VARIABLE p, NEW VARIABLE q, NEW VARIABLE out
  PROVE  /\ Late(mem, seen, todo)!FairSpec
         /\ P!Prophecy(<<rd, seen>>, p)
         /\ Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
         /\ [](out = outBar(seen, p, q))
         => Lin(mem, out, todo)!FairSpec
<1>. DEFINE A == /\ Late(mem, seen, todo)!Spec
                 /\ P!Prophecy(<<rd, seen>>, p)
                 /\ Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
                 /\ [](out = outBar(seen, p, q))
<1>1. A => Lin(mem, out, todo)!Spec  BY Refinement, PTL
<1>2. ASSUME NEW i
      PROVE  A => (i \in Readers /\ Late(mem, seen, todo)!FairRd(i) => Lin(mem, out, todo)!FairRd(i))
  BY ReadFair, PTL
<1>3. ASSUME NEW j
      PROVE  A => (j \in Writers /\ Late(mem, seen, todo)!FairWr(j) => Lin(mem, out, todo)!FairWr(j))
  BY WriteFair, PTL
<1>. HIDE DEF A
<1>4. A /\ (\A i \in Readers : Late(mem, seen, todo)!FairRd(i))
        => \A i \in Readers : Lin(mem, out, todo)!FairRd(i)
  BY <1>2
<1>5. A /\ (\A j \in Writers : Late(mem, seen, todo)!FairWr(j))
        => \A j \in Writers : Lin(mem, out, todo)!FairWr(j)
  BY <1>3
<1>6. /\ A /\ (\A i \in Readers : Late(mem, seen, todo)!FairRd(i))
      /\ \A j \in Writers : Late(mem, seen, todo)!FairWr(j)
      => Lin(mem, out, todo)!FairSpec
  BY <1>1, <1>4, <1>5 DEF Lin!FairSpec
<1>. QED BY <1>6 DEF A, Late!FairSpec
--------------------------------------------------------------------------------
THEOREM LateFairImplementsLinFair == LateFair => LinFair
<1>1. SUFFICES ASSUME NEW VARIABLE mem, NEW VARIABLE seen, NEW VARIABLE todo,
                      Late(mem, seen, todo)!FairSpec
               PROVE  LinFair
  BY EEElim
<1>0. Late(mem, seen, todo)!Spec  BY <1>1, PTL DEF Late!FairSpec
<1>2. \EE p : P!Prophecy(<<rd, seen>>, p)  BY <1>0, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(<<rd, seen>>, p)
               PROVE  LinFair
  BY <1>2, EEElim
<1>4. \EE q : Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)  BY <1>0, StutterExists, PTL
<1>5. SUFFICES ASSUME NEW VARIABLE q, Q!StutterSet(<<rd, wr, mem, seen, todo, p>>, q)
               PROVE  LinFair
  BY <1>4, EEElim
<1>6. \EE out : [](out = outBar(seen, p, q))       (* a variable equal to outBar *)
  <2>1. ASSUME NEW VARIABLE out
        PROVE  [](out = outBar(seen, p, q)) => [](out = outBar(seen, p, q))  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>7. SUFFICES ASSUME NEW VARIABLE out, [](out = outBar(seen, p, q))
               PROVE  LinFair
  BY <1>6, EEElim
<1>8. Lin(mem, out, todo)!FairSpec  BY <1>1, <1>3, <1>5, <1>7, FairRefinement, PTL
<1>. QED BY <1>8, EEIntro
================================================================================
