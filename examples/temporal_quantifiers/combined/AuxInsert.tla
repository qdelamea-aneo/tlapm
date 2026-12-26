------------------------------- MODULE AuxInsert -------------------------------
(* Stuttering steps, as a consequence of the axioms INSERT and TRACE.          *)
(* The number of steps to insert after the c-th change of x (and at the start, *)
(* c = 0) is Num(t, c), where t is the sequence of all values that x takes.    *)
(* It may thus depend on the past, on the change just made, and on the changes *)
(* to come.  This is the common part of AuxStutterAfter and AuxStutterBefore.  *)
EXTENDS AuxKernel
CONSTANT N(_, _)
Num(t, c) == IF N(t, c) \in Nat THEN N(t, c) ELSE 0

Count(x, c, t, s) == \/ s = 0 /\ x' # x /\ s' = Num(t, c')
                     \/ s # 0 /\ x' = x /\ s' = s - 1
Stut(x, c, t, s)  == /\ Trace(x, c, t)
                     /\ s = Num(t, 0)
                     /\ [][Count(x, c, t, s)]_<<s, x>>
                     /\ [](s \in Nat)
                     /\ []<>(s = 0)

(* q is the number of steps that remain until s = 0; a step of the original    *)
(* behavior that leaves x unchanged restarts s, but not q                      *)
H == INSTANCE AuxHistory WITH
       F <- LAMBDA u : u[2] - 1,
       G <- LAMBDA u, w, q : IF u[2] = 0
                               THEN IF w[1] = u[1] THEN 0 ELSE w[2] - 1
                               ELSE IF q = 0 THEN 0 ELSE q - 1
--------------------------------------------------------------------------------
RemA(x, s, q) == /\ <<x, s>>' # <<x, s>>
                 /\ q' = IF s = 0 THEN IF x' = x THEN 0 ELSE s' - 1
                                  ELSE IF q = 0 THEN 0 ELSE q - 1
Rem(x, s, q)  == q = s - 1 /\ [][RemA(x, s, q)]_<<q, <<x, s>>>>

LEMMA Remaining ==
  ASSUME NEW VARIABLE x, NEW VARIABLE s PROVE \EE q : Rem(x, s, q)
<1>1. \EE v : [](v = <<x, s>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x, s>>) => [](v = <<x, s>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x, s>>) => \EE q : Rem(x, s, q)
  <2>1. \EE h : H!Hist(v, h)  BY H!History, AAElim
  <2>2. ASSUME NEW VARIABLE q PROVE [](v = <<x, s>>) /\ H!Hist(v, q) => \EE r : Rem(x, s, r)
    <3>1. v = <<x, s>> /\ q = v[2] - 1 => q = s - 1  OBVIOUS
    <3>2. /\ v = <<x, s>> /\ (v = <<x, s>>)'
          /\ [/\ v' # v
              /\ q' = IF v[2] = 0 THEN IF v'[1] = v[1] THEN 0 ELSE v'[2] - 1
                                  ELSE IF q = 0 THEN 0 ELSE q - 1]_<<q, v>>
          => [RemA(x, s, q)]_<<q, <<x, s>>>>
      BY DEF RemA
    <3>3. [](v = <<x, s>>) /\ H!Hist(v, q) => Rem(x, s, q)
      BY <3>1, <3>2, PTL DEF H!Hist, Rem
    <3>. QED BY <3>3, EEIntro
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, <1>2, EEElim

LEMMA InsertHere ==
  ASSUME NEW VARIABLE x, NEW VARIABLE c, NEW VARIABLE t
  PROVE  \EE s : Insert(<<x, c, t>>, Num(t, c) + 1, s)
<1>1. \EE v, k : [](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
  <2>1. ASSUME NEW VARIABLE v, NEW VARIABLE k
        PROVE  [](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
                 => [](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
    OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v, NEW VARIABLE k
      PROVE  [](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
               => \EE s : Insert(<<x, c, t>>, Num(t, c) + 1, s)
  <2>1. k = Num(t, c) + 1 => k \in Nat \ {0}  BY DEF Num
  <2>2. [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)  BY InsertExists, AAElim
  <2>3. ASSUME NEW VARIABLE s
        PROVE  Insert(v, k, s) => ([](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
                 => \EE r : Insert(<<x, c, t>>, Num(t, c) + 1, r))
    <3>1. /\ v = <<x, c, t>> /\ (v = <<x, c, t>>)'
          /\ k = Num(t, c) + 1 /\ (k = Num(t, c) + 1)'
          /\ [IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
          => [IF s = 0 THEN s' = (Num(t, c) + 1)'
                       ELSE <<x, c, t>>' = <<x, c, t>> /\ s' = s - 1]_<<s, <<x, c, t>>>>
      OBVIOUS
    <3>2. k = Num(t, c) + 1 /\ s = k => s = Num(t, c) + 1  OBVIOUS
    <3>3. Insert(v, k, s) /\ [](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
            => Insert(<<x, c, t>>, Num(t, c) + 1, s)
      BY <3>1, <3>2, PTL DEF Insert
    <3>. QED BY <3>3, EEIntro
  <2>4. (\EE s : Insert(v, k, s)) => ([](v = <<x, c, t>>) /\ [](k = Num(t, c) + 1)
                 => \EE r : Insert(<<x, c, t>>, Num(t, c) + 1, r))
    BY <2>3, EEElim
  <2>. QED BY <2>1, <2>2, <2>4, PTL
<1>. QED BY <1>1, <1>2, EEElim

LEMMA StutteringOf ==
  ASSUME NEW VARIABLE x PROVE \EE c, t, s : Stut(x, c, t, s)
<1>1. \EE h, t : Trace(x, h, t)  BY TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(x, c, t) => \EE a, b, d : Stut(x, a, b, d)
  <2>1. \EE s : Insert(<<x, c, t>>, Num(t, c) + 1, s)  BY InsertHere, PTL
  <2>2. ASSUME NEW VARIABLE s
        PROVE  Insert(<<x, c, t>>, Num(t, c) + 1, s)
                 => (Trace(x, c, t) => \EE a, b, d : Stut(x, a, b, d))
    <3>1. \EE q : Rem(x, s, q)  BY Remaining, PTL
    <3>2. ASSUME NEW VARIABLE q
          PROVE  Rem(x, s, q) => (Insert(<<x, c, t>>, Num(t, c) + 1, s)
                   => (Trace(x, c, t) => \EE a, b, d : Stut(x, a, b, d)))
      <4>. DEFINE T == [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
                  J == [IF s = 0 THEN s' = (Num(t, c) + 1)'
                                 ELSE <<x, c, t>>' = <<x, c, t>> /\ s' = s - 1
                       ]_<<s, <<x, c, t>>>>
                  Inv == s \in Nat /\ q \in Nat /\ (q = 0 \/ q = s - 1) /\ (s = 0 => q = 0)
      <4>1. c = 0 /\ s = Num(t, c) + 1 /\ q = s - 1 => Inv /\ q = Num(t, 0)
        BY DEF Num
      <4>2. Inv /\ T /\ J /\ [RemA(x, s, q)]_<<q, <<x, s>>>> => Inv'
        BY DEF Num, RemA
      <4>3. Inv /\ T /\ J /\ [RemA(x, s, q)]_<<q, <<x, s>>>> => [Count(x, c, t, q)]_<<q, x>>
        BY DEF Num, Count, RemA
      <4>4. Inv => q \in Nat /\ (s = 0 => q = 0)  OBVIOUS
      <4>5. Rem(x, s, q) /\ Insert(<<x, c, t>>, Num(t, c) + 1, s) /\ Trace(x, c, t)
              => Stut(x, c, t, q)
        <5>. HIDE DEF Inv
        <5>. QED BY <4>1, <4>2, <4>3, <4>4, PTL DEF Insert, Trace, Stut, Rem
      <4>. QED BY <4>5, EEIntro
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, <1>2, EEElim

THEOREM Stuttering == \AA x : \EE c, t, s : Stut(x, c, t, s)
BY StutteringOf, AAIntro
================================================================================
