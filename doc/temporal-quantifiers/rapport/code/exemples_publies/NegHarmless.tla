----------------------------- MODULE NegHarmless -----------------------------
(***************************************************************************)
(* What the published example of the locks leaves outside TLAPS: adding    *)
(* the history variable h_turn and the stuttering variable s to Lock is    *)
(* harmless.                                                               *)
(*                                                                         *)
(*   Harmless         Spec <=> \EE h_turn, s : SpecHS                      *)
(*   LockPeterson     Spec => \EE h_turn, s : (Peterson, with the          *)
(*                                             refinement mapping of LockHS) *)
(*   LockPetersonLink the same, with the variables of Peterson themselves  *)
(*                                                                         *)
(* The library gives other variables than LockHS: a counter k and a        *)
(* history h of <<pc, lock, k>>.  sBar(k) is the record that LockHS wants. *)
(***************************************************************************)
EXTENDS Lock

HS(h_turn, s) == INSTANCE LockHSBad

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
        <5>1. CASE l0(self)
          BY <3>2, <4>2, <5>1 DEF HS!procHS, HS!NoStutter, HS!NoHistoryChange, HS!top, Top, HS!l0, l0
        <5>2. CASE cs(self)
          BY <3>2, <4>2, <5>2 DEF HS!procHS, HS!NoStutter, HS!NoHistoryChange, HS!top, Top, HS!cs, cs
        <5>3. CASE l2(self)
          BY <3>2, <4>2, <5>3 DEF HS!procHS, HS!NoStutter, HS!NoHistoryChange, HS!top, Top, HS!l2, l2
        <5>. QED  BY <3>5, <5>1, <5>2, <5>3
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
===============================================================================
