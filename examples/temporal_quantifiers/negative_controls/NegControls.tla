---------------------------- MODULE NegControls ----------------------------
(* FALSE statements (NT1 is true but not provable without a new rule).     *)
(* Every module-level theorem below must have a failing obligation.         *)
EXTENDS Integers, TLAPS
VARIABLES x, y
CONSTANT S

(* N1. Prophecy over a possibly empty set.  Counter-model: S = {}, x       *)
(* constant: the premise holds and p \in {} is impossible.                  *)
THEOREM N1 == [][\E i \in S : x' = i]_x
              => \EE p : /\ p \in S
                         /\ [][x' # x /\ x' = p /\ p' \in S]_<<p, x>>
BY EEProphecy
THEOREM N1b == [][\E i \in S : x' = i]_x
              => \EE p : /\ p \in S
                         /\ [][x' # x /\ x' = p /\ p' \in S]_<<p, x>>
<1>1. S # {}  OBVIOUS                                         \* must fail
<1> QED BY <1>1, EEProphecy

(* N2. A prediction that restricts the visible behaviour: p predicts only  *)
(* 0 or 1 although x can take the value 2.  Counter-model: x = 0, 2, 2...  *)
Any     == x = 0 /\ [][x' \in Nat]_x
P01(p)  == /\ p \in {0, 1}
           /\ [][x' # x /\ x' = p /\ p' \in {0, 1}]_<<p, x>>
THEOREM N2 == Any => \EE p : P01(p)
<1>1. ({0, 1} # {}) /\ [][\E i \in {0, 1} : x' = i]_x => \EE p : P01(p)
  BY EEProphecy                                              \* accepted
<1>2. Any => ({0, 1} # {}) /\ [][\E i \in {0, 1} : x' = i]_x
  <2>1. x' \in Nat => \E i \in {0, 1} : x' = i  OBVIOUS       \* must fail
  <2>2. {0, 1} # {}  OBVIOUS
  <2> QED BY <2>1, <2>2, PTL DEF Any
<1> QED BY <1>1, <1>2, PTL

(* N2b. A prediction that is not discarded after use: x would take one     *)
(* value for ever.  Counter-model: x = 0, 1, 2, 2, ...                      *)
THEOREM N2b == (Nat # {}) /\ [][\E i \in Nat : x' = i]_x
               => \EE p : /\ p \in Nat
                          /\ [][x' # x /\ x' = p /\ p' = p]_<<p, x>>
BY EEProphecy

(* N3. A "stuttering" variable that forces x to change at every tick.      *)
(* Counter-model: x constant.                                               *)
Forced(t) == /\ t = FALSE /\ [][t' = ~t /\ x' # x]_<<t, x>>
            /\ []<><<t' = ~t>>_t
THEOREM N3 == \EE t : Forced(t)
BY EEClock
THEOREM N3b == \EE t : Forced(t)
<1>1. \EE t : t = FALSE /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t  BY EEClock
<1>2. ASSUME NEW VARIABLE u
      PROVE  u = FALSE /\ [][u' = ~u]_u /\ []<><<u' = ~u>>_u
               => \EE t : Forced(t)
  <2>1. SUFFICES ASSUME u = FALSE /\ [][u' = ~u]_u /\ []<><<u' = ~u>>_u
                 PROVE  \EE t : Forced(t)
    OBVIOUS
  <2>2. Forced(u)  BY <2>1, PTL DEF Force                      \* must fail
  <2> QED BY <2>2, EEIntro
<1> QED BY <1>1, <1>2, EEElim

(* N3c. Same with a counter in the shape of EEHistory. *)
THEOREM N3c == \EE s : s = 0 /\ [][x' = x + 1 /\ s' = s + 1]_<<s, x>>
BY EEHistory

(* N4. The intermediate state is VISIBLE: x and y change together in the   *)
(* first specification, one after the other in the second.  No stuttering  *)
(* variable can help.  Counter-model: <<0,0>>, <<1,1>>, <<1,1>>, ...        *)
Both     == x = 0 /\ y = 0 /\ [][x' = x + 1 /\ y' = y + 1]_<<x, y>>
Two(s)   == /\ x = 0 /\ y = 0 /\ s = 0
            /\ [][ \/ s = 0 /\ x' = x + 1 /\ y' = y /\ s' = 1
                   \/ s = 1 /\ x' = x /\ y' = y + 1 /\ s' = 0 ]_<<x, y, s>>
Pace(t)  == /\ t = FALSE
            /\ [][t' = ~t /\ (t \/ <<x, y>>' = <<x, y>>)]_<<t, <<x, y>>>>
            /\ []<><<t' = ~t>>_t
THEOREM N4 == Both => \EE s : Two(s)
<1>1. \EE t : Pace(t)  BY EEPace DEF Pace
<1>2. ASSUME NEW VARIABLE u PROVE Both /\ Pace(u) => \EE s : Two(s)
  <2>1. ASSUME NEW VARIABLE r
        PROVE Both /\ Pace(u) /\ [](r = IF u THEN 1 ELSE 0) => Two(r)
    <3>1. /\ r = (IF u THEN 1 ELSE 0) /\ (r = (IF u THEN 1 ELSE 0))'
          /\ [x' = x + 1 /\ y' = y + 1]_<<x, y>>
          /\ [u' = ~u /\ (u \/ <<x, y>>' = <<x, y>>)]_<<u, <<x, y>>>>
          => [ \/ r = 0 /\ x' = x + 1 /\ y' = y /\ r' = 1
               \/ r = 1 /\ x' = x /\ y' = y + 1 /\ r' = 0 ]_<<x, y, r>>
      OBVIOUS                                                 \* must fail
    <3>2. u = FALSE /\ r = (IF u THEN 1 ELSE 0) => r = 0  OBVIOUS
    <3> QED BY <3>1, <3>2, PTL DEF Both, Pace, Two
  <2> QED BY <2>1, EEIntro
<1> QED BY <1>1, <1>2, EEElim

(* NT1. TRUE, but needs an inserted step: the clock of EEClock may tick    *)
(* only together with x.  This is where the attempt to replace a           *)
(* stuttering variable by EEClock (+ EEHistory) fails.                      *)
PaceX(t) == /\ t = FALSE /\ [][t' = ~t /\ (t \/ x' = x)]_<<t, x>>
            /\ []<><<t' = ~t>>_t
THEOREM NT1 == \EE t : PaceX(t)
<1>1. \EE t : t = FALSE /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t  BY EEClock
<1>2. ASSUME NEW VARIABLE u
      PROVE  u = FALSE /\ [][u' = ~u]_u /\ []<><<u' = ~u>>_u
               => \EE t : PaceX(t)
  <2>1. SUFFICES ASSUME u = FALSE /\ [][u' = ~u]_u /\ []<><<u' = ~u>>_u
                 PROVE  \EE t : PaceX(t)
    OBVIOUS
  <2>2. PaceX(u)  BY <2>1, PTL DEF PaceX                      \* fails
  <2> QED BY <2>2, EEIntro
<1> QED BY <1>1, <1>2, EEElim
THEOREM NT1b == \EE t : PaceX(t)  BY EEClock

(* N5. Soundness probe for the induction technique: a hidden temporal      *)
(* operator with a rigid argument must not be instantiated by a variable.   *)
Q(n) == <>(x # n)
LEMMA Refl == ~(x # x)  OBVIOUS
THEOREM N5 == ASSUME x = 0, <>(x # 0) PROVE FALSE
<1>1. \A n \in Nat : x = n => Q(n)
  <2>1. Q(0)  BY PTL DEF Q
  <2> HIDE DEF Q
  <2> QED BY <2>1
<1> HIDE DEF Q
<1>2. Q(x)  BY <1>1                                           \* must fail
<1> QED BY <1>2, Refl, PTL DEF Q
=============================================================================
