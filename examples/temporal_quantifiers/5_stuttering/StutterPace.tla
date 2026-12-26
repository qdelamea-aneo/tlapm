---------------------------- MODULE StutterPace ----------------------------
(* Stuttering variables from the rule EEPace.                               *)
(*                                                                          *)
(* RULE  EEPace.  For a state function v that does not mention t:           *)
(*     \EE t : /\ t = FALSE                                                 *)
(*             /\ [][t' = ~t /\ (t \/ v' = v)]_<<t, v>>                     *)
(*             /\ []<><<t' = ~t>>_t                                         *)
(* (EEClock, plus: v changes only in the steps where t goes from TRUE to    *)
(* FALSE, so there is a stuttering step before every change of v.)          *)
(*                                                                          *)
(* It is used once below (BY EEPace).  What is proved:                      *)
(*     Stutter == for every N \in Nat, \EE s : Stut(N, s)                   *)
(* where s counts down from N to 0 after every change of x (and at the      *)
(* beginning), x being unchanged, and x changes only when s = 0.            *)
EXTENDS Naturals, NaturalsInduction, TLAPS
VARIABLE x

Count(N, s)  == \/ s = 0 /\ x' # x /\ s' = N
                \/ s # 0 /\ x' = x /\ s' = s - 1
Stut(N, s)   == /\ s = N
                /\ [][Count(N, s)]_<<s, x>>
                /\ []<>(s = 0)
Tick(s, t)   == t' = ~t /\ (t \/ <<x, s>>' = <<x, s>>)
Pace(s, t)   == /\ t = FALSE
                /\ [][Tick(s, t)]_<<t, <<x, s>>>>
                /\ []<><<t' = ~t>>_t
-----------------------------------------------------------------------------
LEMMA Base == \EE s : Stut(0, s)
<1>1. ASSUME NEW VARIABLE r PROVE [](r = 0) => Stut(0, r)
  <2>1. r = 0 /\ (r = 0)' => [Count(0, r)]_<<r, x>>  BY DEF Count
  <2> QED BY <2>1, PTL DEF Stut
<1> QED BY <1>1, EEIntro

(* One more stuttering step.  The clock t ticks forever; b = 1 until the    *)
(* first tick that follows a change of <<x, s>> (a history variable).  The  *)
(* pair (s, b) counts down from n+1.                                        *)
Pending(s, t, b) ==
  /\ b = 1
  /\ [][/\ <<<<x, s>>, t>>' # <<<<x, s>>, t>>
        /\ b' = IF <<x, s>>' # <<x, s>> THEN 1 ELSE 0]_<<b, <<<<x, s>>, t>>>>
More(s, b) == IF s # 0 THEN s + 1 ELSE b

LEMMA Step == ASSUME NEW CONSTANT n, n \in Nat
              PROVE  (\EE s : Stut(n, s)) => \EE s : Stut(n+1, s)
<1>1. ASSUME NEW VARIABLE a PROVE Stut(n, a) => \EE s : Stut(n+1, s)
  <2>1. \EE t : Pace(a, t)
    BY EEPace                          (* v is <<x, a>> *)
  <2>2. ASSUME NEW VARIABLE t
        PROVE  Stut(n, a) /\ Pace(a, t) => \EE s : Stut(n+1, s)
    <3>1. \EE b : Pending(a, t, b)  BY EEHistory
    <3>2. ASSUME NEW VARIABLE b
          PROVE  Stut(n, a) /\ Pace(a, t) /\ Pending(a, t, b)
                   => \EE s : Stut(n+1, s)
      <4>1. ASSUME NEW VARIABLE r
            PROVE  Stut(n, a) /\ Pace(a, t) /\ Pending(a, t, b)
                     /\ [](r = More(a, b)) => Stut(n+1, r)
        <5> DEFINE I == a \in Nat /\ t \in BOOLEAN /\ b \in {0, 1}
                        /\ (t => b = 0)
                   B == /\ <<<<x, a>>, t>>' # <<<<x, a>>, t>>
                        /\ b' = IF <<x, a>>' # <<x, a>> THEN 1 ELSE 0
                   Nxt == /\ [Count(n, a)]_<<a, x>>
                          /\ [Tick(a, t)]_<<t, <<x, a>>>>
                          /\ [B]_<<b, <<<<x, a>>, t>>>>
        <5>1. a = n /\ t = FALSE /\ b = 1 => I  OBVIOUS
        <5>2. I /\ Nxt => I'  BY DEF Count, Tick
        <5>3. a = n /\ b = 1 /\ r = More(a, b) => r = n+1
          BY DEF More
        <5>4. I /\ r = More(a, b) /\ (r = More(a, b))' /\ Nxt
                => [Count(n+1, r)]_<<r, x>>
          <6>1. SUFFICES ASSUME I, r = More(a, b), (r = More(a, b))', Nxt
                         PROVE  [Count(n+1, r)]_<<r, x>>
            OBVIOUS
          <6>2. CASE <<x, a>>' = <<x, a>>
            <7>1. b' = b \/ b' = 0  BY <6>1, <6>2
            <7> QED BY <6>1, <6>2, <7>1 DEF Count, More
          <6>3. CASE <<x, a>>' # <<x, a>>
            <7>1. b = 0 /\ b' = 1 /\ Count(n, a)
              BY <6>1, <6>3 DEF Tick
            <7> QED BY <6>1, <7>1 DEF Count, More
          <6> QED BY <6>2, <6>3
        (* r = 0 infinitely often *)
        <5>5. a = 0 /\ Nxt => t \/ (a = 0)'  BY DEF Tick
        <5>6. ~t /\ <<t' = ~t>>_t => t'  OBVIOUS
        <5>7. I /\ a = 0 /\ t /\ r = More(a, b) => r = 0  BY DEF More
        <5> HIDE DEF I, B
        <5> QED BY <5>1, <5>2, <5>3, <5>4, <5>5, <5>6, <5>7, PTL
                DEF Stut, Pace, Pending, B
      <4> QED BY <4>1, EEIntro
    <3> QED BY <3>1, <3>2, EEElim
  <2> QED BY <2>1, <2>2, EEElim
<1> QED BY <1>1, EEElim

THEOREM Stutter == \A N \in Nat : \EE s : Stut(N, s)
<1> DEFINE Has(n) == \EE s : Stut(n, s)
<1>1. Has(0)  BY Base
<1>2. ASSUME NEW CONSTANT n, n \in Nat PROVE Has(n) => Has(n+1)
  BY <1>2, Step
<1> HIDE DEF Has
<1>3. \A n \in Nat : Has(n) => Has(n+1)  BY <1>2
<1>4. \A n \in Nat : Has(n)  BY <1>1, <1>3, NatInduction, IsaM("blast")
<1> QED BY <1>4 DEF Has
=============================================================================
