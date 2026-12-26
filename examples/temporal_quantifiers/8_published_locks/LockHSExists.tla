----------------------------- MODULE LockHSExists -----------------------------
(***************************************************************************)
(* The published module LockHS adds a history variable h_turn and a        *)
(* stuttering variable s to Lock.  Here it is proved that this removes no  *)
(* behavior of Lock, and what follows for Peterson.                        *)
(*                                                                         *)
(*   Harmless         Spec <=> \EE h_turn, s : SpecHS                      *)
(*   LockPeterson     Spec => \EE h_turn, s : P!Spec, where P is Peterson  *)
(*                    with the refinement mapping of LockHS                *)
(*   LockPetersonLink the same, with the variables of Peterson themselves  *)
(*                                                                         *)
(* The library gives other variables than LockHS: a counter k and a        *)
(* history h of <<pc, lock, k>>.  sBar(k) is the record that LockHS wants. *)
(***************************************************************************)
EXTENDS Lock

HS(h_turn, s) == INSTANCE LockHS

Other(p) == IF p = 1 THEN 2 ELSE 1

(* u and w are the values of <<pc, lock>> before and after a step: two     *)
(* steps are inserted after each step that takes the lock                  *)
S == INSTANCE AuxStuttering WITH
       InitCount <- LAMBDA u : 0,
       Count     <- LAMBDA u, w : IF u[2] = 1 /\ w[2] = 0 THEN 2 ELSE 0

(* the process in the critical section, if there is one                    *)
Owner(q) == IF q[1] = "cs" THEN 1 ELSE 2

(* here u and w are values of <<pc, lock, k>>: h_turn changes in the first *)
(* of the two inserted steps                                               *)
H == INSTANCE AuxHistory WITH
       Init   <- LAMBDA u : 1,
       Update <- LAMBDA u, w, h : IF u[3] = 2 /\ w[3] = 1 THEN Other(Owner(w[1])) ELSE h

Top == [top |-> "top"]
sBar(k) == IF k = 0 THEN Top
                    ELSE [id |-> "l1", ctxt |-> Owner(pc), val |-> k]
-------------------------------------------------------------------------------
LEMMA StutterExists == \EE k : S!After(vars, k)
<1>1. S!Countable(vars) => \EE k : S!After(vars, k)  BY S!AfterExists, AAElim
<1>2. S!CountableInit(vars) /\ S!CountableNext(vars)
  BY DEF S!CountableInit, S!CountableNext
<1>. QED  BY <1>1, <1>2, PTL DEF S!Countable

LEMMA Mapping ==
  ASSUME NEW VARIABLE k, NEW VARIABLE h
  PROVE  Spec /\ S!After(vars, k) /\ H!History(<<pc, lock, k>>, h)
         => HS(h, sBar(k))!SpecHS
<1>. DEFINE Inv == /\ TypeOK
                   /\ k \in 0..2
                   /\ k # 0 => pc[Owner(pc)] = "cs"
<1>1. Init /\ S!AfterInit(vars, k) /\ H!HistoryInit(<<pc, lock, k>>, h)
      => Inv /\ HS(h, sBar(k))!InitHS
  BY DEF Init, S!AfterInit, H!HistoryInit, TypeOK, ProcSet, sBar,
         HS!InitHS, HS!Init, HS!ProcSet, HS!top, Top
<1>2. ASSUME Inv, LockInv, TypeOK', [Next]_vars, [S!AfterNext(vars, k)]_<<k, vars>>,
             [H!HistoryNext(<<pc, lock, k>>, h)]_<<h, <<pc, lock, k>>>>
      PROVE  Inv' /\ [HS(h, sBar(k))!NextHS]_<<HS(h, sBar(k))!vars, h, sBar(k)>>
  <2>. USE <1>2 DEF ProcSet, vars, HS!vars
  <2>1. CASE UNCHANGED <<pc, lock, k>>
    BY <2>1 DEF H!HistoryNext, sBar, Owner
  \* a step of Lock
  <2>2. CASE vars' # vars
    <3>1. k = 0 /\ k' = IF lock = 1 /\ lock' = 0 THEN 2 ELSE 0
      BY <2>2 DEF S!AfterNext
    <3>2. h' = h
      BY <3>1 DEF H!HistoryNext
    <3>3. PICK self \in 1..2 : proc(self)
      BY <2>2 DEF Next
    <3>4. CASE l1(self)
      <4>1. k' = 2 /\ Owner(pc') = self
        BY <3>1, <3>4 DEF l1, TypeOK, LockInv, lockcs, Owner
      <4>2. sBar(k) = Top /\ sBar(k)' = [id |-> "l1", ctxt |-> self, val |-> 2]
        BY <3>1, <4>1 DEF sBar, Top
      <4>3. HS(h, sBar(k))!l1HS(self)
        BY <3>2, <3>4, <4>2 DEF HS!top, Top, HS!l1HS, HS!PostStutter, HS!l1, l1
      <4>. QED  BY <3>4, <4>1, <4>3 DEF HS!NextHS, HS!procHS, l1, TypeOK
    <3>5. CASE l0(self) \/ cs(self) \/ l2(self)
      <4>1. k' = 0
        BY <3>1, <3>5 DEF l0, cs, l2
      <4>2. sBar(k) = Top /\ sBar(k)' = Top
        BY <3>1, <4>1 DEF sBar, Top
      <4>3. HS(h, sBar(k))!procHS(self)
        BY <3>2, <3>5, <4>2 DEF HS!procHS, HS!NoStutter, HS!NoHistoryChange, HS!top, Top,
           HS!l0, HS!cs, HS!l2, l0, cs, l2
      <4>. QED  BY <4>1, <4>3 DEF HS!NextHS
    <3>. QED  BY <3>3, <3>4, <3>5 DEF proc
  \* an inserted step
  <2>3. CASE vars' = vars /\ k' # k
    <3>1. pc' = pc /\ lock' = lock /\ k \in 1..2 /\ k' = k - 1
      BY <2>3 DEF S!AfterNext
    <3>2. h' = IF k = 2 THEN Other(Owner(pc)) ELSE h
      BY <3>1 DEF H!HistoryNext
    <3>. DEFINE self == Owner(pc)
    <3>3. self \in 1..2
      BY DEF Owner
    <3>4. HS(h, sBar(k))!l1HS(self)
      BY <3>1, <3>2 DEF HS!l1HS, HS!PostStutter, sBar, HS!top, Top, Other, HS!Other
    <3>. QED  BY <3>1, <3>3, <3>4 DEF HS!NextHS, HS!procHS
  <2>. QED  BY <2>1, <2>2, <2>3
<1>. HIDE DEF Inv
<1>. QED
  BY <1>1, <1>2, Typing, MutualExclusion, PTL
     DEF Spec, S!After, H!History, HS!SpecHS
-------------------------------------------------------------------------------
(* The other direction is the lemma AddingVariables of LockHS.  It is       *)
(* proved again, because tlapm cannot cite a theorem of an instance with    *)
(* parameters, here HS(h_turn, s)!AddingVariables, when it is temporal.     *)
LEMMA RemoveVariables ==
  ASSUME NEW VARIABLE h_turn, NEW VARIABLE s PROVE HS(h_turn, s)!SpecHS => Spec
<1>1. HS(h_turn, s)!InitHS => Init
  BY DEF HS!InitHS, HS!Init, HS!ProcSet, Init, ProcSet
<1>2. [HS(h_turn, s)!NextHS]_<<HS(h_turn, s)!vars, h_turn, s>> => [Next]_vars
  <2>1. ASSUME NEW self \in 1..2, HS(h_turn, s)!procHS(self)
        PROVE  proc(self) \/ UNCHANGED vars
    BY <2>1 DEF HS!procHS, HS!l1HS, HS!PostStutter, HS!NoStutter, HS!NoHistoryChange,
       HS!l0, HS!l1, HS!cs, HS!l2, HS!vars, proc, l0, l1, cs, l2, vars
  <2>. QED  BY <2>1 DEF HS!NextHS, HS!vars, vars, Next
<1>. QED  BY <1>1, <1>2, PTL DEF HS!SpecHS, Spec

-------------------------------------------------------------------------------
(* Lock and LockHS have the same behaviors of pc and lock                  *)
THEOREM Harmless == Spec <=> \EE h_turn, s : HS(h_turn, s)!SpecHS
<1>1. ASSUME Spec PROVE \EE h_turn, s : HS(h_turn, s)!SpecHS
  <2>1. SUFFICES ASSUME NEW VARIABLE k, S!After(vars, k)
                 PROVE  \EE h_turn, s : HS(h_turn, s)!SpecHS
    BY StutterExists, EEElim
  <2>2. \EE h : H!History(<<pc, lock, k>>, h)  BY H!HistoryExists, AAElim
  <2>3. SUFFICES ASSUME NEW VARIABLE h, H!History(<<pc, lock, k>>, h)
                 PROVE  \EE h_turn, s : HS(h_turn, s)!SpecHS
    BY <2>2, EEElim
  <2>4. HS(h, sBar(k))!SpecHS  BY <1>1, <2>1, <2>3, Mapping, PTL
  <2>. QED  BY <2>4, EEIntro
<1>2. ASSUME NEW VARIABLE h_turn, NEW VARIABLE s
      PROVE  HS(h_turn, s)!SpecHS => Spec
  BY RemoveVariables, PTL
<1>3. (\EE h_turn, s : HS(h_turn, s)!SpecHS) => Spec  BY <1>2, EEElim
<1>. QED  BY <1>1, <1>3, PTL

-------------------------------------------------------------------------------
(* The theorem of LockHS, SpecHS => P!Spec.  It must be proved again too:   *)
(* it has no name, and it is temporal.  Only the first half of the          *)
(* published invariant InvHS is needed.                                     *)
Rec(p, v) == [id |-> "l1", ctxt |-> p, val |-> v]
SInv(s) == s = Top \/ \E p, v \in 1..2 : s = Rec(p, v) /\ pc[p] = "cs"

LEMMA RefinesPeterson ==
  ASSUME NEW VARIABLE h_turn, NEW VARIABLE s
  PROVE  HS(h_turn, s)!SpecHS => HS(h_turn, s)!PSpec /\ []SInv(s)
<1>. DEFINE Step == [HS(h_turn, s)!NextHS]_<<HS(h_turn, s)!vars, h_turn, s>>
            a(p) == HS(h_turn, s)!pc_translation(p, pc[p], s)
            c(p) == HS(h_turn, s)!c_translation(a(p))
<1>. USE DEF ProcSet, HS!ProcSet, HS!P!ProcSet, Other, HS!Other, HS!P!Other, vars, HS!vars
<1>1. HS(h_turn, s)!InitHS => SInv(s) /\ HS(h_turn, s)!P!Init
  BY DEF HS!InitHS, HS!Init, HS!P!Init, SInv, HS!top, Top,
         HS!pc_translation, HS!c_translation
<1>2. ASSUME Step, TypeOK, TypeOK', LockInv, LockInv', SInv(s)
      PROVE  SInv(s)' /\ [HS(h_turn, s)!P!Next]_(HS(h_turn, s)!P!vars)
  <2>. USE <1>2
  <2>1. CASE UNCHANGED <<pc, lock, h_turn, s>>
    BY <2>1, Isa DEF HS!P!vars, SInv
  \* a step of process self changes a(self) from old to new, and nothing else
  <2>. DEFINE Moves(self, old, new) == /\ a(self) = old /\ a(self)' = new
                                       /\ a(Other(self))' = a(Other(self))
              Idle(self) == a(Other(self)) \in {"a0", "a1"}
  <2>2. ASSUME NEW self \in 1..2, HS(h_turn, s)!l1HS(self)
        PROVE  SInv(s)' /\ HS(h_turn, s)!P!Next
    <3>1. CASE s = Top
      <4>1. /\ pc[self] = "l1" /\ pc' = [pc EXCEPT ![self] = "cs"] /\ h_turn' = h_turn
            /\ s' = Rec(self, 2) /\ s' # Top
        BY <2>2, <3>1 DEF HS!l1HS, HS!PostStutter, HS!l1, HS!top, Top, Rec
      <4>2. pc'[self] = "cs" /\ pc'[Other(self)] = pc[Other(self)]
            /\ pc[Other(self)] \in {"l0", "l1"}
        BY <4>1 DEF TypeOK, LockInv, lockcs
      <4>3. Moves(self, "a1", "a2") /\ Idle(self)
        BY <3>1, <4>1, <4>2 DEF HS!pc_translation, HS!top, Top, Rec
      <4>4. HS(h_turn, s)!P!a1(self)
        BY <4>1, <4>3 DEF HS!P!a1, HS!c_translation
      <4>. QED  BY <4>1, <4>2, <4>4 DEF HS!P!Next, HS!P!proc, SInv
    <3>2. ASSUME NEW p \in 1..2, NEW v \in 1..2, s = Rec(p, v), pc[p] = "cs"
          PROVE  SInv(s)' /\ HS(h_turn, s)!P!Next
      <4>0. s # Top
        BY <3>2 DEF Top, Rec
      <4>1. p = self /\ pc' = pc /\ s' = IF v = 1 THEN Top ELSE Rec(self, 1)
        BY <2>2, <3>2, <4>0 DEF HS!l1HS, HS!PostStutter, HS!top, Top, Rec
      <4>2. pc[Other(self)] \in {"l0", "l1"}
        BY <3>2, <4>1 DEF TypeOK, LockInv, lockcs
      <4>3. CASE v = 2
        <5>1. s' = Rec(self, 1) /\ s' # Top /\ h_turn' = Other(self)
          BY <2>2, <4>1, <4>3 DEF HS!l1HS, Rec, HS!top, Top
        <5>2. Moves(self, "a2", "a3") /\ Idle(self)
          BY <3>2, <4>0, <4>1, <4>2, <4>3, <5>1 DEF HS!pc_translation, HS!top, Top, Rec
        <5>3. HS(h_turn, s)!P!a2(self)
          BY <5>1, <5>2 DEF HS!P!a2, HS!c_translation
        <5>. QED  BY <3>2, <4>1, <5>1, <5>3 DEF HS!P!Next, HS!P!proc, SInv
      <4>4. CASE v = 1
        <5>1. s' = Top /\ h_turn' = h_turn
          BY <2>2, <4>1, <4>4 DEF HS!l1HS, HS!top, Top
        <5>2. Moves(self, "a3", "cs") /\ Idle(self)
          BY <3>2, <4>0, <4>1, <4>2, <4>4, <5>1 DEF HS!pc_translation, HS!top, Top, Rec
        <5>3. HS(h_turn, s)!P!a3(self)
          BY <5>1, <5>2 DEF HS!P!a3, HS!c_translation
        <5>. QED  BY <5>1, <5>3 DEF HS!P!Next, HS!P!proc, SInv
      <4>. QED  BY <4>3, <4>4
    <3>. QED  BY <3>1, <3>2 DEF SInv
  <2>3. ASSUME NEW self \in 1..2,
               \/ HS(h_turn, s)!NoStutter(HS(h_turn, s)!NoHistoryChange(HS(h_turn, s)!l0(self)))
               \/ HS(h_turn, s)!NoStutter(HS(h_turn, s)!NoHistoryChange(HS(h_turn, s)!cs(self)))
               \/ HS(h_turn, s)!NoStutter(HS(h_turn, s)!NoHistoryChange(HS(h_turn, s)!l2(self)))
        PROVE  SInv(s)' /\ HS(h_turn, s)!P!Next
    <3>1. /\ s = Top /\ s' = Top /\ h_turn' = h_turn
          /\ \/ HS(h_turn, s)!l0(self) \/ HS(h_turn, s)!cs(self) \/ HS(h_turn, s)!l2(self)
      BY <2>3 DEF HS!NoStutter, HS!NoHistoryChange, HS!top, Top
    <3>2. HS(h_turn, s)!P!a0(self) \/ HS(h_turn, s)!P!cs(self) \/ HS(h_turn, s)!P!a4(self)
      BY <3>1 DEF HS!l0, HS!cs, HS!l2, HS!P!a0, HS!P!cs, HS!P!a4, TypeOK,
                  HS!pc_translation, HS!c_translation, HS!top, Top
    <3>. QED  BY <3>1, <3>2 DEF HS!P!Next, HS!P!proc, SInv
  <2>. QED  BY <2>1, <2>2, <2>3 DEF HS!NextHS, HS!procHS
<1>. QED
  BY <1>1, <1>2, RemoveVariables, Typing, MutualExclusion, PTL
     DEF HS!SpecHS, HS!PSpec, HS!P!Spec

(* hence Lock implements Peterson, with the mapping of LockHS              *)
THEOREM LockPeterson == Spec => \EE h_turn, s : HS(h_turn, s)!PSpec
<1>1. ASSUME NEW VARIABLE h_turn, NEW VARIABLE s
      PROVE  HS(h_turn, s)!SpecHS => \EE h, t : HS(h, t)!PSpec
  <2>1. HS(h_turn, s)!SpecHS => HS(h_turn, s)!PSpec  BY RefinesPeterson, PTL
  <2>. QED  BY <2>1, EEIntro
<1>2. (\EE h_turn, s : HS(h_turn, s)!SpecHS) => \EE h, t : HS(h, t)!PSpec
  BY <1>1, EEElim
<1>. QED  BY Harmless, <1>2, PTL

(* The same theorem, with the three variables of Peterson hidden.  Then the *)
(* link between Lock and Peterson must be stated: without it, the theorem   *)
(* would only say that Peterson has a behavior.                            *)
Pet(ppc, c, turn) == INSTANCE Peterson WITH pc <- ppc

Link(ppc) == \A p \in 1..2 : /\ pc[p] = "l0" <=> ppc[p] = "a0"
                             /\ pc[p] = "l1" <=> ppc[p] = "a1"
                             /\ pc[p] = "cs" <=> ppc[p] \in {"a2", "a3", "cs"}
                             /\ pc[p] = "l2" <=> ppc[p] = "a4"

THEOREM LockPetersonLink ==
  Spec => \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Link(ppc)
<1>1. ASSUME NEW VARIABLE h_turn, NEW VARIABLE s
      PROVE  HS(h_turn, s)!SpecHS
             => \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Link(ppc)
  <2>. DEFINE a == [p \in ProcSet |-> HS(h_turn, s)!pc_translation(p, pc[p], s)]
  <2>1. HS(h_turn, s)!SpecHS => HS(h_turn, s)!PSpec    \* this is Pet(a, c, h_turn)!Spec
    BY RefinesPeterson, PTL
  <2>2. TypeOK /\ SInv(s) => Link(a)
    BY DEF TypeOK, ProcSet, SInv, Rec, Top, HS!top, Link, HS!pc_translation
  <2>3. HS(h_turn, s)!SpecHS => []Link(a)
    BY <2>2, RefinesPeterson, RemoveVariables, Typing, PTL
  <2>. QED  BY <2>1, <2>3, EEIntro
<1>2. (\EE h_turn, s : HS(h_turn, s)!SpecHS)
      => \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Link(ppc)
  BY <1>1, EEElim
<1>. QED  BY Harmless, <1>2, PTL
===============================================================================
