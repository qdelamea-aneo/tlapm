------------------------------ MODULE AuxProphecy ------------------------------
(* Arrays of predictions, as a consequence of the axiom TRACE.                 *)
(* For every d \in D, p[d] is a prediction, in Pi, for the next step that      *)
(* changes v and satisfies C(d, v, v'); that step satisfies P(d, p[d], v, v'), *)
(* and the prediction is kept until then.  D is an arbitrary constant set.     *)
(*                                                                             *)
(*   Possible(v) => \EE p : Array(v, p)                                        *)
EXTENDS AuxKernel
CONSTANTS D, Pi, C(_, _, _), P(_, _, _, _)

Possible(v) == /\ Pi # {}
               /\ [][\A d \in D : C(d, v, v') => \E i \in Pi : P(d, i, v, v')]_v
Next(v, p)  == /\ v' # v
               /\ p' \in [D -> Pi]
               /\ \A d \in D : IF C(d, v, v') THEN P(d, p[d], v, v')
                                              ELSE p'[d] = p[d]
Array(v, p) == p \in [D -> Pi] /\ [][Next(v, p)]_<<p, v>>
--------------------------------------------------------------------------------
(* The prediction for d, for a given sequence t of values of v, at step n: the *)
(* choice made at the first step k >= n that uses the prediction for d.  Uses  *)
(* is the set of these steps; it does not change from n to n+1 when step n is  *)
(* not in it.                                                                  *)
Uses(t, d, n) == {k \in Nat : k >= n /\ C(d, t[k], t[k+1])}
First(S)      == CHOOSE k \in S : \A j \in S : k =< j
Good(t, d, S) == {i \in Pi : S # {} /\ P(d, i, t[First(S)], t[First(S)+1])}
Pick(t, d, S) == IF Good(t, d, S) # {} THEN CHOOSE i \in Good(t, d, S) : TRUE
                                       ELSE CHOOSE i \in Pi : TRUE
Guess(t, n)   == [d \in D |-> Pick(t, d, Uses(t, d, n))]

LEMMA GuessType == Pi # {} => \A t, n : Guess(t, n) \in [D -> Pi]
<1>1. ASSUME Pi # {}, NEW t, NEW d, NEW S PROVE Pick(t, d, S) \in Pi
  <2>1. Good(t, d, S) \subseteq Pi  BY DEF Good
  <2>. QED BY <1>1, <2>1 DEF Pick
<1>. QED BY <1>1 DEF Guess

LEMMA GuessKept ==
  ASSUME NEW t, NEW n \in Nat, NEW d \in D, ~C(d, t[n], t[n+1])
  PROVE  Guess(t, n+1)[d] = Guess(t, n)[d]
<1>1. Uses(t, d, n+1) = Uses(t, d, n)  BY DEF Uses
<1>. QED BY <1>1 DEF Guess

LEMMA GuessGood ==
  ASSUME NEW t, NEW n \in Nat, NEW d \in D, C(d, t[n], t[n+1]),
         \E i \in Pi : P(d, i, t[n], t[n+1])
  PROVE  P(d, Guess(t, n)[d], t[n], t[n+1])
<1>. DEFINE S == Uses(t, d, n)
<1>1. n \in S /\ \A j \in S : j \in Nat /\ n =< j  BY DEF Uses
<1>. HIDE DEF S
<1>2. First(S) = n  BY <1>1 DEF First
<1>3. Good(t, d, S) # {}  BY <1>1, <1>2 DEF Good
<1>4. Pick(t, d, S) \in Good(t, d, S)  BY <1>3 DEF Pick
<1>5. P(d, Pick(t, d, S), t[n], t[n+1])  BY <1>4, <1>2 DEF Good
<1>. QED BY <1>5 DEF Guess, S
--------------------------------------------------------------------------------
LEMMA ArrayOf ==
  ASSUME NEW VARIABLE v PROVE Possible(v) => \EE p : Array(v, p)
<1>0. \EE h, t : Trace(v, h, t)  BY TraceExists, AAElim
<1>1. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(v, c, t) => (Possible(v) => \EE p : Array(v, p))
  <2>1. ASSUME NEW VARIABLE r
        PROVE  Trace(v, c, t) /\ Possible(v) /\ [](r = Guess(t, c)) => Array(v, r)
    <3>. DEFINE A == [v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
                E == [\A d \in D : C(d, v, v') => \E i \in Pi : P(d, i, v, v')]_v
    <3>0. Pi # {} => (Pi # {})'  OBVIOUS               (* Pi is constant *)
    <3>1. c = 0 => c \in Nat  OBVIOUS
    <3>2. c \in Nat /\ A => (c \in Nat)'  OBVIOUS
    <3>3. Pi # {} /\ r = Guess(t, c) => r \in [D -> Pi]  BY GuessType
    <3>4. /\ Pi # {} /\ c \in Nat /\ A /\ E
          /\ v = t[c] /\ (v = t[c])'
          /\ r = Guess(t, c) /\ (r = Guess(t, c))'
          => [Next(v, r)]_<<r, v>>
      <4>1. SUFFICES ASSUME Pi # {}, c \in Nat, A, E, v = t[c], (v = t[c])',
                            r = Guess(t, c), (r = Guess(t, c))', <<r, v>>' # <<r, v>>
                     PROVE  Next(v, r)
        OBVIOUS
      <4>2. v' # v /\ c' = c + 1 /\ t' = t  BY <4>1
      <4>3. v = t[c] /\ v' = t[c+1] /\ r = Guess(t, c) /\ r' = Guess(t, c+1)
        BY <4>1, <4>2
      <4>4. r' \in [D -> Pi]  BY <4>1, <4>3, GuessType
      <4>5. ASSUME NEW d \in D, C(d, v, v') PROVE P(d, r[d], v, v')
        <5>1. \E i \in Pi : P(d, i, v, v')  BY <4>1, <4>2, <4>5
        <5>. QED BY <4>1, <4>3, <4>5, <5>1, GuessGood
      <4>6. ASSUME NEW d \in D, ~C(d, v, v') PROVE r'[d] = r[d]
        BY <4>1, <4>3, <4>6, GuessKept
      <4>. QED BY <4>2, <4>4, <4>5, <4>6 DEF Next
    <3>. QED BY <3>0, <3>1, <3>2, <3>3, <3>4, PTL DEF Trace, Possible, Array
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>0, <1>1, EEElim

THEOREM ProphecyArray == \AA v : Possible(v) => \EE p : Array(v, p)
BY ArrayOf, AAIntro
================================================================================
