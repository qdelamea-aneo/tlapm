------------------------------ MODULE AuxStutter ------------------------------
(* A stuttering variable s that counts down to 0 before x may change again.    *)
(*   After:  the count is K0(x) at the start and K(x, x') after a change of x. *)
(*   Before: every change of x is preceded by exactly K(x, x') steps; m is the *)
(*           number of steps, r the number of remaining steps.                 *)
EXTENDS AuxKernel
CONSTANTS K0(_), K(_, _)

AfterA(x, s) == \/ s = 0 /\ x' # x /\ s' = K(x, x')
                \/ s # 0 /\ x' = x /\ s' = s - 1
After(x, s)  == s = K0(x) /\ [][AfterA(x, s)]_<<s, x>> /\ []<>(s = 0)

BeforeA(x, r, m) == \/ r = 0 /\ x' # x /\ m = K(x, x') /\ m' \in Nat /\ r' = m'
                    \/ r # 0 /\ x' = x /\ m' = m /\ r' = r - 1
Before(x, r, m)  == /\ m \in Nat /\ r = m
                    /\ [][BeforeA(x, r, m)]_<<r, m, x>>
                    /\ []<>(r = 0)

IA == INSTANCE AuxInsert WITH N <- LAMBDA t, c : IF c = 0 THEN K0(t[0]) ELSE K(t[c-1], t[c])
IB == INSTANCE AuxInsert WITH N <- LAMBDA t, c : K(t[c], t[c+1])

LEMMA AfterOf ==
  ASSUME NEW VARIABLE x
  PROVE  K0(x) \in Nat /\ [][K(x, x') \in Nat]_x => \EE s : After(x, s)
<1>1. \EE c, t, s : IA!Stut(x, c, t, s)  BY IA!Stuttering, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t, NEW VARIABLE q
      PROVE  IA!Stut(x, c, t, q)
               => (K0(x) \in Nat /\ [][K(x, x') \in Nat]_x => \EE s : After(x, s))
  <2>. DEFINE T == [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
  <2>1. K0(x) \in Nat /\ x = t[c] /\ c = 0 /\ q = IA!Num(t, 0) => q = K0(x) /\ c \in Nat
    BY DEF IA!Num
  <2>2. c \in Nat /\ T => (c \in Nat)'  OBVIOUS
  <2>3. /\ c \in Nat /\ T /\ x = t[c] /\ (x = t[c])'
        /\ [K(x, x') \in Nat]_x /\ [IA!Count(x, c, t, q)]_<<q, x>>
        => [AfterA(x, q)]_<<q, x>>
    BY DEF IA!Num, IA!Count, AfterA
  <2>4. K0(x) \in Nat /\ [][K(x, x') \in Nat]_x /\ IA!Stut(x, c, t, q) => After(x, q)
    BY <2>1, <2>2, <2>3, PTL DEF After, IA!Stut, IA!Trace
  <2>. QED BY <2>4, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

LEMMA BeforeOf ==
  ASSUME NEW VARIABLE x
  PROVE  [][K(x, x') \in Nat]_x => \EE r, m : Before(x, r, m)
<1>1. \EE c, t, s : IB!Stut(x, c, t, s)  BY IB!Stuttering, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t, NEW VARIABLE q
      PROVE  IB!Stut(x, c, t, q)
               => ([][K(x, x') \in Nat]_x => \EE r, m : Before(x, r, m))
  <2>1. ASSUME NEW VARIABLE r, NEW VARIABLE m
        PROVE  /\ [][K(x, x') \in Nat]_x /\ IB!Stut(x, c, t, q)
               /\ [](r = q) /\ [](m = IB!Num(t, c))
               => Before(x, r, m)
    <3>. DEFINE T == [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
    <3>1. c = 0 /\ q = IB!Num(t, 0) /\ r = q /\ m = IB!Num(t, c)
            => c \in Nat /\ m \in Nat /\ r = m
      BY DEF IB!Num
    <3>2. c \in Nat /\ T => (c \in Nat)'  OBVIOUS
    <3>3. /\ c \in Nat /\ T /\ x = t[c] /\ (x = t[c])'
          /\ r = q /\ (r = q)' /\ m = IB!Num(t, c) /\ (m = IB!Num(t, c))'
          /\ [K(x, x') \in Nat]_x /\ [IB!Count(x, c, t, q)]_<<q, x>>
          => [BeforeA(x, r, m)]_<<r, m, x>>
      BY DEF IB!Num, IB!Count, BeforeA
    <3>4. r = q /\ q = 0 => r = 0  OBVIOUS
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, PTL DEF Before, IB!Stut, IB!Trace
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

THEOREM StutterAfter ==
  \AA x : K0(x) \in Nat /\ [][K(x, x') \in Nat]_x => \EE s : After(x, s)
BY AfterOf, AAIntro

THEOREM StutterBefore ==
  \AA x : [][K(x, x') \in Nat]_x => \EE r, m : Before(x, r, m)
BY BeforeOf, AAIntro
================================================================================
