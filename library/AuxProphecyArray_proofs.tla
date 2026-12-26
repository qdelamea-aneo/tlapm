----------------------- MODULE AuxProphecyArray_proofs -----------------------
(* The proof of the theorem of module AuxProphecyArray, from the axiom TRACE. *)
EXTENDS AuxProphecyArray, AuxKernel

(* The prediction for d, for a sequence t of values of v, at step n: the      *)
(* choice made at the first step k >= n that uses the prediction for d.       *)
(* UsedAt is the set of these steps; it does not change from n to n+1 when    *)
(* step n is not in it.                                                       *)
UsedAt(t, d, n) == {k \in Nat : k >= n /\ Uses(d, t[k], t[k+1])}
First(S)        == CHOOSE k \in S : \A j \in S : k =< j
Right(t, d, S)  == {i \in Values : S # {} /\ Good(d, i, t[First(S)], t[First(S)+1])}
Pick(t, d, S)   == IF Right(t, d, S) # {} THEN CHOOSE i \in Right(t, d, S) : TRUE
                                          ELSE CHOOSE i \in Values : TRUE
Guess(t, n)     == [d \in Index |-> Pick(t, d, UsedAt(t, d, n))]

LEMMA GuessType == Values # {} => \A t, n : Guess(t, n) \in [Index -> Values]
<1>1. ASSUME Values # {}, NEW t, NEW d, NEW S PROVE Pick(t, d, S) \in Values
  <2>1. Right(t, d, S) \subseteq Values  BY DEF Right
  <2>. QED BY <1>1, <2>1 DEF Pick
<1>. QED BY <1>1 DEF Guess

LEMMA GuessKept ==
  ASSUME NEW t, NEW n \in Nat, NEW d \in Index, ~Uses(d, t[n], t[n+1])
  PROVE  Guess(t, n+1)[d] = Guess(t, n)[d]
<1>1. UsedAt(t, d, n+1) = UsedAt(t, d, n)  BY DEF UsedAt
<1>. QED BY <1>1 DEF Guess

LEMMA GuessGood ==
  ASSUME NEW t, NEW n \in Nat, NEW d \in Index, Uses(d, t[n], t[n+1]),
         \E i \in Values : Good(d, i, t[n], t[n+1])
  PROVE  Good(d, Guess(t, n)[d], t[n], t[n+1])
<1>. DEFINE S == UsedAt(t, d, n)
<1>1. n \in S /\ \A j \in S : j \in Nat /\ n =< j  BY DEF UsedAt
<1>. HIDE DEF S
<1>2. First(S) = n  BY <1>1 DEF First
<1>3. Right(t, d, S) # {}  BY <1>1, <1>2 DEF Right
<1>4. Pick(t, d, S) \in Right(t, d, S)  BY <1>3 DEF Pick
<1>5. Good(d, Pick(t, d, S), t[n], t[n+1])  BY <1>4, <1>2 DEF Right
<1>. QED BY <1>5 DEF Guess, S
-----------------------------------------------------------------------------
LEMMA ProphecyOf ==
  ASSUME NEW VARIABLE v PROVE Possible(v) => \EE p : Prophecy(v, p)
<1>1. \EE c, t : Trace(v, c, t)  BY TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(v, c, t) => (Possible(v) => \EE p : Prophecy(v, p))
  <2>. DEFINE p == Guess(t, c)
              A == [v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
  <2>1. c = 0 => c \in Nat  OBVIOUS
  <2>2. c \in Nat /\ A => (c \in Nat)'  OBVIOUS
  <2>3. PossibleInit => ProphecyInit(p)  BY GuessType DEF PossibleInit, ProphecyInit
  <2>4. /\ PossibleInit /\ [PossibleNext(v)]_v
        /\ c \in Nat /\ A /\ v = t[c] /\ (v = t[c])'
        => [ProphecyNext(v, p)]_<<p, v>>
    <3>1. SUFFICES ASSUME Values # {}, [PossibleNext(v)]_v, c \in Nat, A,
                          v = t[c], (v = t[c])', <<p, v>>' # <<p, v>>
                   PROVE  ProphecyNext(v, p)
      BY DEF PossibleInit
    <3>2. v' # v /\ c' = c + 1 /\ t' = t  BY <3>1
    <3>3. v = t[c] /\ v' = t[c+1] /\ p' = Guess(t, c+1)  BY <3>1, <3>2
    <3>. HIDE DEF p
    <3>4. p = Guess(t, c)  BY DEF p
    <3>5. p' \in [Index -> Values]  BY <3>1, <3>3, GuessType
    <3>6. ASSUME NEW d \in Index, Uses(d, v, v') PROVE Good(d, p[d], v, v')
      <4>1. \E i \in Values : Good(d, i, v, v')  BY <3>1, <3>2, <3>6 DEF PossibleNext
      <4>. QED BY <3>1, <3>3, <3>4, <3>6, <4>1, GuessGood
    <3>7. ASSUME NEW d \in Index, ~Uses(d, v, v') PROVE p'[d] = p[d]
      BY <3>1, <3>3, <3>4, <3>7, GuessKept
    <3>. QED BY <3>2, <3>5, <3>6, <3>7 DEF ProphecyNext
  <2>5. Trace(v, c, t) /\ Possible(v) => Prophecy(v, p)
    <3>1. PossibleInit => PossibleInit'  BY DEF PossibleInit       (* a constant *)
    <3>. QED BY <2>1, <2>2, <2>3, <2>4, <3>1, PTL DEF Trace, Possible, Prophecy
  <2>. QED BY <2>5, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

THEOREM ProphecyExists_proved == \AA v : Possible(v) => \EE p : Prophecy(v, p)
BY ProphecyOf, AAIntro
=============================================================================
