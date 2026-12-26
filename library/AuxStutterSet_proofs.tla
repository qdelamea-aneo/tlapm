------------------------ MODULE AuxStutterSet_proofs ------------------------
(* The proof of the theorem of module AuxStutterSet: AuxStuttering gives the   *)
(* number s of steps that remain, AuxHistory the set d given last, and q is    *)
(* the set of the first s elements of d.                                       *)
EXTENDS AuxStutterSet, FiniteSetTheorems, TLAPS

H == INSTANCE AuxHistory WITH Init   <- LAMBDA u : InitTasks(u),
                              Update <- LAMBDA u, w, h : Tasks(u, w)
C == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : Cardinality(InitTasks(u)),
                                 Count     <- LAMBDA u, w : Cardinality(Tasks(u, w))
-----------------------------------------------------------------------------
(* The first n elements of d, in some enumeration of d.                        *)
Enum(d)    == CHOOSE f : f \in Bijection(1..Cardinality(d), d)
Rest(d, n) == {Enum(d)[i] : i \in 1..n}

LEMMA RestFacts ==
  ASSUME NEW d, IsFiniteSet(d)
  PROVE  /\ Cardinality(d) \in Nat
         /\ Rest(d, Cardinality(d)) = d
         /\ \A n \in 0..Cardinality(d) :
              /\ (Rest(d, n) = {}) <=> (n = 0)
              /\ n # 0 => \E e \in Rest(d, n) : Rest(d, n-1) = Rest(d, n) \ {e}
<1>. DEFINE c == Cardinality(d)
            f == Enum(d)
<1>1. c \in Nat /\ f \in Bijection(1..c, d)
  BY FS_CardinalityType DEF Enum, ExistsBijection
<1>. HIDE DEF f, c
<1>2. /\ \A y \in d : \E i \in 1..c : f[i] = y
      /\ \A i \in 1..c : f[i] \in d
      /\ \A i, j \in 1..c : f[i] = f[j] => i = j
  BY <1>1 DEF Bijection, Injection, Surjection, IsInjective
<1>3. {f[i] : i \in 1..c} = d  BY <1>2
<1>4. ASSUME NEW n \in 0..c
      PROVE  /\ ({f[i] : i \in 1..n} = {}) <=> (n = 0)
             /\ n # 0 => \E e \in {f[i] : i \in 1..n} :
                           {f[i] : i \in 1..(n-1)} = {f[i] : i \in 1..n} \ {e}
  <2>1. n = 0 => {f[i] : i \in 1..n} = {}  BY <1>1
  <2>2. n # 0 => n \in 1..n /\ n - 1 \in Nat /\ n \in 1..c  BY <1>1
  <2>3. n # 0 => {f[i] : i \in 1..(n-1)} = {f[i] : i \in 1..n} \ {f[n]}
    <3>1. n # 0 => \A i \in 1..n : i \in 1..c /\ (i # n <=> i \in 1..(n-1))  BY <1>1
    <3>2. n # 0 => \A i \in 1..(n-1) : i \in 1..n  BY <1>1
    <3>. QED BY <2>2, <3>1, <3>2, <1>2
  <2>. QED BY <2>1, <2>2, <2>3
<1>. QED BY <1>1, <1>3, <1>4 DEF Rest, f, c
--------------------------------------------------------------------------------
LEMMA StutterSetOf ==
  ASSUME NEW VARIABLE x PROVE Finite(x) => \EE q : StutterSet(x, q)
<1>1. Finite(x) => \EE s : C!After(x, s)
  <2>1. C!Countable(x) => \EE s : C!After(x, s)  BY C!AfterExists, AAElim
  <2>2. FiniteInit(x) => C!CountableInit(x)
    BY FS_CardinalityType DEF FiniteInit, C!CountableInit
  <2>3. [FiniteNext(x)]_x => [C!CountableNext(x)]_x
    BY FS_CardinalityType DEF FiniteNext, C!CountableNext
  <2>. QED BY <2>1, <2>2, <2>3, PTL DEF Finite, C!Countable
<1>2. \EE d : H!History(x, d)  BY H!HistoryExists, AAElim
<1>3. ASSUME NEW VARIABLE s, NEW VARIABLE d
      PROVE  C!After(x, s) /\ H!History(x, d) /\ Finite(x) => StutterSet(x, Rest(d, s))
  <2>. DEFINE q   == Rest(d, s)
              Inv == IsFiniteSet(d) /\ s \in 0..Cardinality(d)
              HA  == [H!HistoryNext(x, d)]_<<d, x>>
              CA  == [C!AfterNext(x, s)]_<<s, x>>
  <2>1. FiniteInit(x) /\ H!HistoryInit(x, d) /\ C!AfterInit(x, s)
          => Inv /\ StutterSetInit(x, q)
    BY FS_CardinalityType, RestFacts
       DEF FiniteInit, H!HistoryInit, C!AfterInit, StutterSetInit
  <2>2. Inv => (s = 0 => q = {})  BY RestFacts
  <2>3. Inv /\ HA /\ CA /\ [FiniteNext(x)]_x => Inv' /\ [StutterSetNext(x, q)]_<<q, x>>
    <3>1. SUFFICES ASSUME Inv, HA, CA, [FiniteNext(x)]_x
                   PROVE  Inv' /\ [StutterSetNext(x, q)]_<<q, x>>
      OBVIOUS
    <3>2. CASE x' # x
      <4>1. d' = Tasks(x, x') /\ s = 0 /\ s' = Cardinality(d') /\ IsFiniteSet(d')
        BY <3>1, <3>2 DEF H!HistoryNext, C!AfterNext, FiniteNext
      <4>2. Inv'  BY <4>1, FS_CardinalityType
      <4>3. q = {} /\ q' = Tasks(x, x')  BY <3>1, <4>1, RestFacts
      <4>. QED BY <3>2, <4>2, <4>3 DEF StutterSetNext
    <3>3. CASE x' = x
      <4>1. d' = d  BY <3>1, <3>3 DEF H!HistoryNext
      <4>2. CASE s' = s  BY <3>1, <3>3, <4>1, <4>2
      <4>3. CASE s # 0 /\ s' = s - 1
        <5>1. Cardinality(d) \in Nat  BY <3>1, FS_CardinalityType
        <5>2. Inv'  BY <3>1, <4>1, <4>3, <5>1
        <5>3. \E e \in Rest(d, s) : Rest(d, s-1) = Rest(d, s) \ {e}
          BY <3>1, <4>3, RestFacts
        <5>. QED BY <3>3, <4>1, <4>3, <5>2, <5>3 DEF StutterSetNext
      <4>. QED BY <3>1, <3>3, <4>2, <4>3 DEF C!AfterNext
    <3>. QED BY <3>2, <3>3
  <2>. HIDE DEF Inv, q
  <2>4. q = {} => Rest(d, s) = {}  BY DEF q
  <2>5. C!After(x, s) /\ H!History(x, d) /\ Finite(x) => StutterSet(x, q)
    BY <2>1, <2>2, <2>3, PTL DEF C!After, H!History, Finite, StutterSet
  <2>. QED BY <2>5 DEF q
<1>4. ASSUME NEW VARIABLE s
      PROVE  C!After(x, s) => (Finite(x) => \EE q : StutterSet(x, q))
  <2>1. ASSUME NEW VARIABLE d
        PROVE  H!History(x, d) => (C!After(x, s) => (Finite(x) => \EE q : StutterSet(x, q)))
    <3>1. H!History(x, d) /\ C!After(x, s) /\ Finite(x) => StutterSet(x, Rest(d, s))
      BY <1>3, PTL
    <3>. QED BY <3>1, EEIntro
  <2>. QED BY <1>2, <2>1, EEElim
<1>5. (\EE s : C!After(x, s)) => (Finite(x) => \EE q : StutterSet(x, q))
  BY <1>4, EEElim
<1>. QED BY <1>1, <1>5, PTL

THEOREM StutterSetExists_proved == \AA x : Finite(x) => \EE q : StutterSet(x, q)
BY StutterSetOf, AAIntro
=============================================================================
