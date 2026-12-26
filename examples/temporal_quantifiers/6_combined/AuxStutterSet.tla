----------------------------- MODULE AuxStutterSet -----------------------------
(* A stuttering variable q whose value is a finite SET of tasks.  A step that  *)
(* changes x hands out the set S(x, x'); before x may change again, one        *)
(* stuttering step is made for every element of q and removes that element.    *)
(* This is the form needed when one step of an implementation is the           *)
(* linearization point of several operations: each removal is one of them.     *)
(* The order of the removals is not specified.                                 *)
(* x must contain all the variables of the implementation, except those that   *)
(* never change alone: a variable left out may change in a stuttering step.    *)
(*                                                                             *)
(* Derived from AuxStutter (the number of steps that remain) and AuxHistory    *)
(* (the set handed out last, which the counter alone does not remember).       *)
EXTENDS AuxKernel, FiniteSetTheorems
CONSTANTS S0(_), S(_, _)

DropA(x, q) == \/ q = {} /\ x' # x /\ q' = S(x, x')
               \/ x' = x /\ \E e \in q : q' = q \ {e}
Drop(x, q)  == q = S0(x) /\ [][DropA(x, q)]_<<q, x>> /\ []<>(q = {})
Finite(x)   == IsFiniteSet(S0(x)) /\ [][IsFiniteSet(S(x, x'))]_x

H == INSTANCE AuxHistory WITH F <- LAMBDA u : S0(u), G <- LAMBDA u, w, h : S(u, w)
C == INSTANCE AuxStutter WITH K0 <- LAMBDA u : Cardinality(S0(u)),
                              K  <- LAMBDA u, w : Cardinality(S(u, w))
--------------------------------------------------------------------------------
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
LEMMA StutterSetOf == ASSUME NEW VARIABLE x PROVE Finite(x) => \EE q : Drop(x, q)
<1>. DEFINE Cnt == Cardinality(S0(x)) \in Nat /\ [][Cardinality(S(x, x')) \in Nat]_x
<1>1. Finite(x) => Cnt
  <2>1. IsFiniteSet(S0(x)) => Cardinality(S0(x)) \in Nat  BY FS_CardinalityType
  <2>2. [IsFiniteSet(S(x, x'))]_x => [Cardinality(S(x, x')) \in Nat]_x
    BY FS_CardinalityType
  <2>. QED BY <2>1, <2>2, PTL DEF Finite
<1>2. Cnt => \EE s : C!After(x, s)  BY C!StutterAfter, AAElim
<1>3. \EE d : H!Hist(x, d)  BY H!History, AAElim
<1>4. ASSUME NEW VARIABLE s, NEW VARIABLE d
      PROVE  C!After(x, s) /\ H!Hist(x, d) => (Finite(x) => \EE q : Drop(x, q))
  <2>1. ASSUME NEW VARIABLE q
        PROVE  C!After(x, s) /\ H!Hist(x, d) /\ Finite(x) /\ [](q = Rest(d, s))
                 => Drop(x, q)
    <3>. DEFINE Inv == IsFiniteSet(d) /\ s \in 0..Cardinality(d)
                HA  == [x' # x /\ d' = S(x, x')]_<<d, x>>
    <3>1. IsFiniteSet(S0(x)) /\ d = S0(x) /\ s = Cardinality(S0(x)) => Inv
      BY FS_CardinalityType
    <3>2. Inv /\ HA /\ [C!AfterA(x, s)]_<<s, x>> /\ [IsFiniteSet(S(x, x'))]_x => Inv'
      <4>1. SUFFICES ASSUME Inv, HA, [C!AfterA(x, s)]_<<s, x>>, [IsFiniteSet(S(x, x'))]_x
                     PROVE  IsFiniteSet(d') /\ s' \in 0..Cardinality(d')
        OBVIOUS
      <4>2. Cardinality(d) \in Nat  BY <4>1, FS_CardinalityType
      <4>3. CASE x' # x
        <5>1. d' = S(x, x') /\ s' = Cardinality(S(x, x')) /\ IsFiniteSet(S(x, x'))
          BY <4>1, <4>3 DEF C!AfterA
        <5>2. Cardinality(S(x, x')) \in Nat  BY <5>1, FS_CardinalityType
        <5>. QED BY <5>1, <5>2
      <4>4. CASE x' = x
        <5>1. d' = d  BY <4>1, <4>4
        <5>2. s' = s \/ (s # 0 /\ s' = s - 1)  BY <4>1, <4>4 DEF C!AfterA
        <5>. QED BY <4>1, <4>2, <5>1, <5>2
      <4>. QED BY <4>3, <4>4
    <3>3. IsFiniteSet(S0(x)) /\ d = S0(x) /\ s = Cardinality(S0(x)) /\ q = Rest(d, s)
            => q = S0(x)
      BY RestFacts
    <3>4. Inv /\ q = Rest(d, s) => (s = 0 => q = {})  BY RestFacts
    <3>5. /\ Inv /\ Inv' /\ HA /\ [C!AfterA(x, s)]_<<s, x>>
          /\ q = Rest(d, s) /\ (q = Rest(d, s))'
          => [DropA(x, q)]_<<q, x>>
      <4>1. SUFFICES ASSUME Inv, Inv', HA, [C!AfterA(x, s)]_<<s, x>>,
                            q = Rest(d, s), q' = Rest(d', s')
                     PROVE  [DropA(x, q)]_<<q, x>>
        OBVIOUS
      <4>3. CASE x' # x
        <5>1. d' = S(x, x') /\ s = 0 /\ s' = Cardinality(S(x, x'))
          BY <4>1, <4>3 DEF C!AfterA
        <5>2. q = {}  BY <4>1, <5>1, RestFacts
        <5>3. q' = S(x, x')  BY <4>1, <5>1, RestFacts
        <5>. QED BY <4>3, <5>2, <5>3 DEF DropA
      <4>4. CASE x' = x
        <5>1. d' = d  BY <4>1, <4>4
        <5>2. CASE s' = s  BY <4>1, <4>4, <5>1, <5>2
        <5>3. CASE s # 0 /\ s' = s - 1
          <6>1. \E e \in Rest(d, s) : Rest(d, s-1) = Rest(d, s) \ {e}
            BY <4>1, <5>3, RestFacts
          <6>. QED BY <4>1, <4>4, <5>1, <5>3, <6>1 DEF DropA
        <5>. QED BY <4>1, <4>4, <5>2, <5>3 DEF C!AfterA
      <4>. QED BY <4>3, <4>4
    <3>. HIDE DEF Inv
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, PTL DEF C!After, H!Hist, Finite, Drop
  <2>. QED BY <2>1, EEIntro
<1>5. ASSUME NEW VARIABLE d
      PROVE  H!Hist(x, d) => ((\EE s : C!After(x, s)) => (Finite(x) => \EE q : Drop(x, q)))
  <2>1. ASSUME NEW VARIABLE s
        PROVE  C!After(x, s) => (H!Hist(x, d) => (Finite(x) => \EE q : Drop(x, q)))
    BY <1>4, PTL
  <2>2. (\EE s : C!After(x, s)) => (H!Hist(x, d) => (Finite(x) => \EE q : Drop(x, q)))
    BY <2>1, EEElim
  <2>. QED BY <2>2, PTL
<1>6. (\EE d : H!Hist(x, d))
        => ((\EE s : C!After(x, s)) => (Finite(x) => \EE q : Drop(x, q)))
  BY <1>5, EEElim
<1>. HIDE DEF Cnt
<1>. QED BY <1>1, <1>2, <1>3, <1>6, PTL

THEOREM StutterSet == \AA x : Finite(x) => \EE q : Drop(x, q)
BY StutterSetOf, AAIntro
================================================================================
