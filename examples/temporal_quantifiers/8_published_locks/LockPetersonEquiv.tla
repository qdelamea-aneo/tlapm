-------------------------- MODULE LockPetersonEquiv --------------------------
(***************************************************************************)
(* Lock and Peterson are equivalent, for an observer who sees the state of *)
(* Peterson only through the refinement mapping of the module Peterson:    *)
(*                                                                         *)
(*   Spec <=> \EE ppc, c, turn : /\ Pet(ppc, c, turn)!Spec                 *)
(*                               /\ [](<<pc, lock>> = this mapping)        *)
(*                                                                         *)
(* From right to left, this is the theorem Refinement of Peterson.  From   *)
(* left to right, it is new, and LockHS does not give it: there, a process *)
(* that has taken the lock is still at a2 or a3, which the mapping of      *)
(* Peterson shows as "l1", and not as "cs".  The steps a1 and a2 must be   *)
(* inserted BEFORE the step that takes the lock.  Then one must know, two  *)
(* steps before, which process will take it: this is a prophecy.           *)
(*                                                                         *)
(*   p     the process that will take the lock next        (AuxProphecy)   *)
(*   m, s  2 if the next step of Lock takes the lock, and the number of    *)
(*         inserted steps that remain before it   (AuxStuttering, Before)  *)
(*   h     the variable turn                               (AuxHistory)    *)
(***************************************************************************)
EXTENDS Lock

Pet(ppc, c, turn) == INSTANCE Peterson WITH pc <- ppc

(* what the mapping of the module Peterson shows of its state              *)
Seen(ppc, c, turn) ==
  /\ pc = [q \in ProcSet |-> Pet(ppc, c, turn)!pc_translation(ppc[q])]
  /\ lock = Pet(ppc, c, turn)!lock_translation

Other(q) == IF q = 1 THEN 2 ELSE 1

(* u and w are the values, before and after a step, of <<pc, lock>> for P, *)
(* of <<pc, lock, p>> for S and of <<pc, lock, p, s, m>> for H             *)
Takes(u, w) == u[2] = 1 /\ w[2] = 0

P == INSTANCE AuxProphecy WITH
       Values <- 1..2,
       Uses   <- Takes,
       Good   <- LAMBDA i, u, w : w[1][i] = "cs"
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 0,
       Count     <- LAMBDA u, w : IF Takes(u, w) THEN 2 ELSE 0
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : 1,
       Update <- LAMBDA u, w, h : IF /\ u[4] = 1 /\ w[4] = 0
                                     /\ w[5] = 2 /\ w[2] = 1 /\ w[1][w[3]] = "l1"
                                  THEN Other(w[3]) ELSE h

(* p is about to take the lock.  The test of pc and lock is needed: when   *)
(* Lock stops, m is any number.                                            *)
Entering(p, m) == m = 2 /\ lock = 1 /\ pc[p] = "l1"

ppcBar(p, s, m) ==
  [q \in 1..2 |-> CASE pc[q] = "l0" -> "a0"
                    [] pc[q] = "cs" -> "cs"
                    [] pc[q] = "l2" -> "a4"
                    [] OTHER -> IF q = p /\ Entering(p, m)
                                THEN IF s = 2 THEN "a1" ELSE IF s = 1 THEN "a2" ELSE "a3"
                                ELSE "a1"]
cBar(p, s, m) == [q \in 1..2 |-> ppcBar(p, s, m)[q] \in {"a2", "a3", "cs", "a4"}]
-------------------------------------------------------------------------------
LEMMA ProphecyExists == Spec => \EE p : P!Prophecy(vars, p)
<1>1. P!Possible(vars) => \EE p : P!Prophecy(vars, p)  BY P!ProphecyExists, AAElim
<1>2. P!PossibleInit  BY DEF P!PossibleInit
<1>3. TypeOK /\ [Next]_vars => [P!PossibleNext(vars)]_vars
  BY DEF TypeOK, ProcSet, Next, proc, l0, l1, cs, l2, vars, P!PossibleNext, Takes
<1>. QED  BY <1>1, <1>2, <1>3, Typing, PTL DEF Spec, P!Possible

LEMMA StutterExists ==
  ASSUME NEW VARIABLE p PROVE \EE s, m : S!Before(<<pc, lock, p>>, s, m)
<1>1. [][S!CountableNext(<<pc, lock, p>>)]_<<pc, lock, p>>
      => \EE s, m : S!Before(<<pc, lock, p>>, s, m)
  BY S!BeforeExists, AAElim
<1>2. S!CountableNext(<<pc, lock, p>>)  BY DEF S!CountableNext
<1>. QED  BY <1>1, <1>2, PTL

LEMMA Mapping ==
  ASSUME NEW VARIABLE p, NEW VARIABLE s, NEW VARIABLE m, NEW VARIABLE h
  PROVE  /\ Spec /\ P!Prophecy(vars, p) /\ S!Before(<<pc, lock, p>>, s, m)
         /\ H!History(<<pc, lock, p, s, m>>, h)
         => /\ Pet(ppcBar(p, s, m), cBar(p, s, m), h)!Spec
            /\ []Seen(ppcBar(p, s, m), cBar(p, s, m), h)
<1>. DEFINE Inv == /\ TypeOK /\ LockInv
                   /\ lock = 0 => \E q \in 1..2 : lockcs(q)
                   /\ p \in 1..2 /\ s \in Nat /\ m \in Nat /\ s <= m
            a(q)    == ppcBar(p, s, m)[q]
            Step    == /\ [Next]_vars
                       /\ [P!ProphecyNext(vars, p)]_<<p, vars>>
                       /\ [S!BeforeNext(<<pc, lock, p>>, s, m)]_<<s, m, <<pc, lock, p>>>>
                       /\ [H!HistoryNext(<<pc, lock, p, s, m>>, h)]_<<h, <<pc, lock, p, s, m>>>>
<1>. USE DEF ProcSet, vars
<1>1. /\ Init /\ P!ProphecyInit(p) /\ S!BeforeInit(s, m)
      /\ H!HistoryInit(<<pc, lock, p, s, m>>, h)
      => Inv /\ Pet(ppcBar(p, s, m), cBar(p, s, m), h)!Init
  BY DEF Init, P!ProphecyInit, S!BeforeInit, H!HistoryInit, TypeOK, LockInv, lockcs,
         Pet!Init, Pet!ProcSet, ppcBar, cBar
<1>2. Inv => Seen(ppcBar(p, s, m), cBar(p, s, m), h)
  BY DEF Seen, TypeOK, LockInv, lockcs, ppcBar, Pet!pc_translation, Pet!lock_translation,
         Pet!ProcSet
<1>3. ASSUME Inv, LockInv', Step
      PROVE  Inv' /\ [Pet(ppcBar(p, s, m), cBar(p, s, m), h)!Next]_(Pet(ppcBar(p, s, m), cBar(p, s, m), h)!vars)
  <2>. USE <1>3
  <2>1. CASE UNCHANGED <<pc, lock, p, s, m>>
    BY <2>1 DEF H!HistoryNext, ppcBar, cBar, Entering, Pet!vars, TypeOK, LockInv, lockcs
  \* a step of process self changes a(self) from old to new, and nothing else
  <2>. DEFINE Moves(self, old, new) == /\ a(self) = old /\ a(self)' = new
                                       /\ a(Other(self))' = a(Other(self))
  \* a step of Lock
  <2>2. CASE vars' # vars
    <3>1. /\ s = 0 /\ m = (IF lock = 1 /\ lock' = 0 THEN 2 ELSE 0)
          /\ m' \in Nat /\ s' = m' /\ p' \in 1..2 /\ h' = h
          /\ lock = 1 /\ lock' = 0 => pc'[p] = "cs"
      BY <2>2 DEF P!ProphecyNext, S!BeforeNext, H!HistoryNext, Takes
    <3>2. PICK self \in 1..2 : proc(self)
      BY <2>2 DEF Next
    <3>3. CASE l1(self)
      <4>1. p = self /\ m = 2 /\ pc[Other(self)] \in {"l0", "l1"}
        BY <3>1, <3>3 DEF l1, TypeOK, LockInv, lockcs, Other
      <4>2. Moves(self, "a3", "cs") /\ a(Other(self)) \in {"a0", "a1"}
        BY <3>1, <3>3, <4>1 DEF l1, TypeOK, ppcBar, Entering, Other
      <4>3. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a3(self)
        BY <3>1, <4>2 DEF Pet!a3, cBar, ppcBar, Other, Pet!Other
      <4>4. Inv'
        BY <3>1, <3>3 DEF l1, TypeOK, lockcs
      <4>. QED  BY <4>3, <4>4 DEF Pet!Next, Pet!proc
    <3>4. CASE l0(self) \/ cs(self) \/ l2(self)
      <4>1. m = 0
        BY <3>1, <3>4 DEF l0, cs, l2
      <4>2. \/ Moves(self, "a0", "a1") \/ Moves(self, "cs", "a4") \/ Moves(self, "a4", "a0")
        BY <3>1, <3>4, <4>1 DEF l0, cs, l2, TypeOK, LockInv, lockcs, ppcBar, Entering, Other
      <4>3. ASSUME Moves(self, "a0", "a1") PROVE Pet(ppcBar(p, s, m), cBar(p, s, m), h)!proc(self)
        <5>1. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a0(self)
          BY <3>1, <4>3 DEF Pet!a0, cBar, ppcBar, Other
        <5>. QED  BY <5>1 DEF Pet!proc
      <4>4. ASSUME Moves(self, "cs", "a4") PROVE Pet(ppcBar(p, s, m), cBar(p, s, m), h)!proc(self)
        <5>1. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!cs(self)
          BY <3>1, <4>4 DEF Pet!cs, cBar, ppcBar, Other
        <5>. QED  BY <5>1 DEF Pet!proc
      <4>5. ASSUME Moves(self, "a4", "a0") PROVE Pet(ppcBar(p, s, m), cBar(p, s, m), h)!proc(self)
        <5>1. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a4(self)
          BY <3>1, <4>5 DEF Pet!a4, cBar, ppcBar, Other
        <5>. QED  BY <5>1 DEF Pet!proc
      <4>6. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!proc(self)
        BY <4>2, <4>3, <4>4, <4>5
      <4>7. Inv'
        BY <3>1, <3>4 DEF l0, cs, l2, TypeOK, LockInv, lockcs
      <4>. QED  BY <4>6, <4>7 DEF Pet!Next
    <3>. QED  BY <3>2, <3>3, <3>4 DEF proc
  \* an inserted step
  <2>3. CASE vars' = vars /\ s' # s
    <3>1. /\ pc' = pc /\ lock' = lock /\ p' = p /\ m' = m /\ s # 0 /\ s' = s - 1
      BY <2>3 DEF P!ProphecyNext, S!BeforeNext
    <3>2. h' = IF s = 1 /\ Entering(p, m) THEN Other(p) ELSE h
      BY <3>1 DEF H!HistoryNext, Entering
    <3>3. Inv'
      BY <3>1 DEF TypeOK, LockInv, lockcs
    <3>4. CASE ~Entering(p, m)
      BY <3>1, <3>2, <3>3, <3>4 DEF ppcBar, cBar, Entering, Pet!vars
    <3>5. CASE Entering(p, m) /\ s = 2
      <4>1. Moves(p, "a1", "a2") /\ h' = h
        BY <3>1, <3>2, <3>5 DEF ppcBar, Entering, Other
      <4>2. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a1(p)
        BY <3>1, <4>1 DEF Pet!a1, cBar, ppcBar, Other
      <4>. QED  BY <3>3, <4>2 DEF Pet!Next, Pet!proc
    <3>6. CASE Entering(p, m) /\ s = 1
      <4>1. Moves(p, "a2", "a3") /\ h' = Other(p)
        BY <3>1, <3>2, <3>6 DEF ppcBar, Entering, Other
      <4>2. Pet(ppcBar(p, s, m), cBar(p, s, m), h)!a2(p)
        BY <3>1, <4>1 DEF Pet!a2, cBar, ppcBar, Other, Pet!Other
      <4>. QED  BY <3>3, <4>2 DEF Pet!Next, Pet!proc
    <3>. QED  BY <3>1, <3>4, <3>5, <3>6 DEF Entering
  <2>. QED  BY <2>1, <2>2, <2>3 DEF S!BeforeNext, P!ProphecyNext
<1>. HIDE DEF Inv
<1>. QED
  BY <1>1, <1>2, <1>3, MutualExclusion, PTL
     DEF Spec, P!Prophecy, S!Before, H!History, Pet!Spec
-------------------------------------------------------------------------------
THEOREM LockImplementsPeterson ==
  Spec => \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn)
<1>. DEFINE Goal == \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn)
<1>1. SUFFICES ASSUME Spec PROVE Goal
  OBVIOUS
<1>2. \EE p : P!Prophecy(vars, p)  BY <1>1, ProphecyExists, PTL
<1>3. SUFFICES ASSUME NEW VARIABLE p, P!Prophecy(vars, p) PROVE Goal
  BY <1>2, EEElim
<1>4. \EE s, m : S!Before(<<pc, lock, p>>, s, m)  BY StutterExists, PTL
<1>5. SUFFICES ASSUME NEW VARIABLE s, NEW VARIABLE m, S!Before(<<pc, lock, p>>, s, m)
               PROVE  Goal
  BY <1>4, EEElim
<1>6. \EE h : H!History(<<pc, lock, p, s, m>>, h)  BY H!HistoryExists, AAElim
<1>7. SUFFICES ASSUME NEW VARIABLE h, H!History(<<pc, lock, p, s, m>>, h) PROVE Goal
  BY <1>6, EEElim
<1>8. /\ Pet(ppcBar(p, s, m), cBar(p, s, m), h)!Spec
      /\ []Seen(ppcBar(p, s, m), cBar(p, s, m), h)
  BY <1>1, <1>3, <1>5, <1>7, Mapping, PTL
<1>. QED  BY <1>8, EEIntro
-------------------------------------------------------------------------------
(* The other direction is the theorem Refinement of the module Peterson,   *)
(* and its two invariants.  They are proved again, because tlapm cannot    *)
(* cite Pet(ppc, c, turn)!Refinement: see README.md.                       *)
LEMMA PetersonImplementsLock ==
  ASSUME NEW VARIABLE ppc, NEW VARIABLE c, NEW VARIABLE turn
  PROVE  Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn) => Spec
<1>. DEFINE Inv  == Pet(ppc, c, turn)!TypeOK /\ Pet(ppc, c, turn)!Inv
            Step == [Pet(ppc, c, turn)!Next]_(Pet(ppc, c, turn)!vars)
<1>. USE DEF ProcSet, Pet!ProcSet, Pet!Other
<1>1. Pet(ppc, c, turn)!Init => Inv
  BY DEF Pet!Init, Pet!TypeOK, Pet!Inv, Pet!lockcs
<1>2. Pet(ppc, c, turn)!Init /\ Seen(ppc, c, turn) => Init
  BY DEF Pet!Init, Seen, Init, Pet!pc_translation, Pet!lock_translation
<1>3. ASSUME Inv, Step PROVE Inv'
  <2>. USE <1>3 DEF Pet!TypeOK
  <2>1. ASSUME NEW self \in 1..2, Pet(ppc, c, turn)!proc(self)  PROVE Inv'
    <3>. USE DEF Pet!Inv, Pet!lockcs
    <3>1. CASE Pet(ppc, c, turn)!a0(self)  BY <3>1 DEF Pet!a0
    <3>2. CASE Pet(ppc, c, turn)!a1(self)  BY <3>2 DEF Pet!a1
    <3>3. CASE Pet(ppc, c, turn)!a2(self)  BY <3>3 DEF Pet!a2
    <3>4. CASE Pet(ppc, c, turn)!a3(self)  BY <3>4 DEF Pet!a3
    <3>5. CASE Pet(ppc, c, turn)!cs(self)  BY <3>5 DEF Pet!cs
    <3>6. CASE Pet(ppc, c, turn)!a4(self)  BY <3>6 DEF Pet!a4
    <3>. QED  BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Pet!proc
  <2>2. CASE UNCHANGED Pet(ppc, c, turn)!vars
    BY <2>2 DEF Pet!vars, Pet!Inv, Pet!lockcs
  <2>. QED  BY <2>1, <2>2 DEF Pet!Next
<1>4. ASSUME Inv, Inv', Step, Seen(ppc, c, turn), Seen(ppc, c, turn)'
      PROVE  [Next]_vars
  <2>. USE <1>4 DEF Pet!TypeOK, vars
  <2>1. ASSUME NEW self \in 1..2, Pet(ppc, c, turn)!proc(self)
        PROVE  proc(self) \/ UNCHANGED vars
    <3>. USE DEF Seen, Pet!pc_translation, Pet!lock_translation
    <3>1. CASE Pet(ppc, c, turn)!a0(self)
      <4>1. l0(self)  BY <3>1 DEF Pet!a0, l0
      <4>. QED  BY <4>1 DEF proc
    <3>2. CASE Pet(ppc, c, turn)!a1(self)  BY <3>2 DEF Pet!a1
    <3>3. CASE Pet(ppc, c, turn)!a2(self)  BY <3>3 DEF Pet!a2
    <3>4. CASE Pet(ppc, c, turn)!a3(self)
      <4>1. l1(self)  BY <3>4 DEF Pet!a3, l1, Pet!Inv, Pet!lockcs
      <4>. QED  BY <4>1 DEF proc
    <3>5. CASE Pet(ppc, c, turn)!cs(self)
      <4>1. cs(self)  BY <3>5 DEF Pet!cs, cs
      <4>. QED  BY <4>1 DEF proc
    <3>6. CASE Pet(ppc, c, turn)!a4(self)
      <4>1. l2(self)  BY <3>6 DEF Pet!a4, l2, Pet!Inv, Pet!lockcs
      <4>. QED  BY <4>1 DEF proc
    <3>. QED  BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF Pet!proc
  <2>2. CASE UNCHANGED Pet(ppc, c, turn)!vars
    BY <2>2 DEF Pet!vars, Seen, Pet!lock_translation
  <2>. QED  BY <2>1, <2>2 DEF Pet!Next, Next
<1>. HIDE DEF Inv
<1>. QED  BY <1>1, <1>2, <1>3, <1>4, PTL DEF Pet!Spec, Spec

THEOREM Equivalence ==
  Spec <=> \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn)
<1>1. (\EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn)) => Spec
  BY PetersonImplementsLock, EEElim
<1>. QED  BY <1>1, LockImplementsPeterson, PTL
===============================================================================
