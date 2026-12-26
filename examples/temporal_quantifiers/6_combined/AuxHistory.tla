------------------------------ MODULE AuxHistory ------------------------------
(* History variables, as a consequence of the axiom TRACE.                     *)
(*                                                                             *)
(*   \EE h : h = F(v) /\ [][v' # v /\ h' = G(v, v', h)]_<<h, v>>               *)
(*                                                                             *)
(* F and G are CONSTANT operators: they are given by the INSTANCE.  That h     *)
(* does not occur in v, F, G, and that h' does not occur in the new value,     *)
(* are consequences of the binding rules of TLA+, not side conditions.         *)
EXTENDS AuxKernel, NaturalsInduction
CONSTANTS F(_), G(_, _, _)

Hist(v, h) == /\ h = F(v)
              /\ [][v' # v /\ h' = G(v, v', h)]_<<h, v>>
--------------------------------------------------------------------------------
(* The values of the history variable, for a given sequence t of values of v.  *)
Val(t) == CHOOSE f : f = [n \in Nat |->
                            IF n = 0 THEN F(t[0]) ELSE G(t[n-1], t[n], f[n-1])]

LEMMA ValDef == \A t : /\ Val(t)[0] = F(t[0])
                       /\ \A n \in Nat : Val(t)[n+1] = G(t[n], t[n+1], Val(t)[n])
<1>1. SUFFICES ASSUME NEW t
               PROVE  /\ Val(t)[0] = F(t[0])
                      /\ \A n \in Nat : Val(t)[n+1] = G(t[n], t[n+1], Val(t)[n])
  OBVIOUS
<1>. DEFINE Step(a, n) == G(t[n-1], t[n], a)
<1>2. NatInductiveDefHypothesis(Val(t), F(t[0]), Step)
  BY DEF NatInductiveDefHypothesis, Val
<1>3. NatInductiveDefConclusion(Val(t), F(t[0]), Step)
  BY <1>2, NatInductiveDef
<1>4. \A n \in Nat : Val(t)[n] = IF n = 0 THEN F(t[0]) ELSE Step(Val(t)[n-1], n)
  BY <1>3 DEF NatInductiveDefConclusion
<1>. HIDE DEF Val
<1>5. \A n \in Nat : n+1 \in Nat /\ n+1 # 0 /\ (n+1)-1 = n  OBVIOUS
<1>. QED BY <1>4, <1>5, Isa

LEMMA HistoryOf == ASSUME NEW VARIABLE v PROVE \EE h : Hist(v, h)
<1>1. \EE h, t : Trace(v, h, t)  BY TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(v, c, t) => \EE h : Hist(v, h)
  <2>1. ASSUME NEW VARIABLE r
        PROVE  Trace(v, c, t) /\ [](r = Val(t)[c]) => Hist(v, r)
    <3>. DEFINE A == [v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
    <3>1. c = 0 => c \in Nat  OBVIOUS
    <3>2. c = 0 /\ v = t[c] /\ r = Val(t)[c] => r = F(v)  BY ValDef
    <3>3. c \in Nat /\ A => (c \in Nat)'  OBVIOUS
    <3>4. /\ c \in Nat /\ A
          /\ v = t[c] /\ (v = t[c])'
          /\ r = Val(t)[c] /\ (r = Val(t)[c])'
          => [v' # v /\ r' = G(v, v', r)]_<<r, v>>
      BY ValDef
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, PTL DEF Trace, Hist
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

THEOREM History == \AA v : \EE h : Hist(v, h)
BY HistoryOf, AAIntro
================================================================================
