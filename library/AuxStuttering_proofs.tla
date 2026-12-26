------------------------ MODULE AuxStuttering_proofs ------------------------
(* The proofs of the theorems of module AuxStuttering, from AuxInsert.     *)
EXTENDS AuxStuttering, TLAPS

IA == INSTANCE AuxInsert WITH
        Count <- LAMBDA t, n : IF n = 0 THEN InitCount(t[0]) ELSE Count(t[n-1], t[n])
IB == INSTANCE AuxInsert WITH
        Count <- LAMBDA t, n : Count(t[n], t[n+1])

LEMMA AfterOf ==
  ASSUME NEW VARIABLE x PROVE Countable(x) => \EE s : After(x, s)
<1>1. \EE c, t, s : IA!Steps(x, c, t, s)  BY IA!StepsExist, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t, NEW VARIABLE s
      PROVE  IA!Steps(x, c, t, s) => (Countable(x) => \EE q : After(x, q))
  <2>. DEFINE T == [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
  <2>1. CountableInit(x) /\ x = t[c] /\ c = 0 /\ IA!StepsInit(t, s)
          => AfterInit(x, s) /\ c \in Nat
    BY DEF IA!Number, IA!StepsInit, CountableInit, AfterInit
  <2>2. c \in Nat /\ T => (c \in Nat)'  OBVIOUS
  <2>3. /\ c \in Nat /\ T /\ x = t[c] /\ (x = t[c])'
        /\ [CountableNext(x)]_x /\ [IA!StepsNext(x, c, t, s)]_<<s, x>>
        => [AfterNext(x, s)]_<<s, x>>
    BY DEF IA!Number, IA!StepsNext, CountableNext, AfterNext
  <2>4. Countable(x) /\ IA!Steps(x, c, t, s) => After(x, s)
    BY <2>1, <2>2, <2>3, PTL DEF After, Countable, IA!Steps, IA!Trace
  <2>. QED BY <2>4, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

LEMMA BeforeOf ==
  ASSUME NEW VARIABLE x PROVE [][CountableNext(x)]_x => \EE s, m : Before(x, s, m)
<1>1. \EE c, t, s : IB!Steps(x, c, t, s)  BY IB!StepsExist, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t, NEW VARIABLE s
      PROVE  IB!Steps(x, c, t, s) => ([][CountableNext(x)]_x => \EE q, n : Before(x, q, n))
  <2>. DEFINE T == [x' # x /\ c' = c + 1 /\ t' = t]_<<c, t, x>>
              m == IB!Number(t, c)
  <2>1. c = 0 /\ IB!StepsInit(t, s) => c \in Nat /\ BeforeInit(s, m)
    BY DEF IB!Number, IB!StepsInit, BeforeInit
  <2>2. c \in Nat /\ T => (c \in Nat)'  OBVIOUS
  <2>3. /\ c \in Nat /\ T /\ x = t[c] /\ (x = t[c])'
        /\ [CountableNext(x)]_x /\ [IB!StepsNext(x, c, t, s)]_<<s, x>>
        => [BeforeNext(x, s, m)]_<<s, m, x>>
    BY DEF IB!Number, IB!StepsNext, CountableNext, BeforeNext
  <2>4. [][CountableNext(x)]_x /\ IB!Steps(x, c, t, s) => Before(x, s, m)
    <3>. HIDE DEF m
    <3>. QED BY <2>1, <2>2, <2>3, PTL DEF Before, IB!Steps, IB!Trace
  <2>. QED BY <2>4, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

THEOREM AfterExists_proved == \AA x : Countable(x) => \EE s : After(x, s)
BY AfterOf, AAIntro

THEOREM BeforeExists_proved ==
  \AA x : [][CountableNext(x)]_x => \EE s, m : Before(x, s, m)
BY BeforeOf, AAIntro
=============================================================================
