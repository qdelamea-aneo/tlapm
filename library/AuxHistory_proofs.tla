-------------------------- MODULE AuxHistory_proofs --------------------------
(* The proof of the theorem of module AuxHistory, from the axiom TRACE.    *)
EXTENDS AuxHistory, AuxKernel, NaturalsInduction

(* The values of the history variable, for a sequence t of values of v.    *)
Val(t) == CHOOSE f : f = [n \in Nat |->
                            IF n = 0 THEN Init(t[0]) ELSE Update(t[n-1], t[n], f[n-1])]

LEMMA ValDef == \A t : /\ Val(t)[0] = Init(t[0])
                       /\ \A n \in Nat : Val(t)[n+1] = Update(t[n], t[n+1], Val(t)[n])
<1>1. SUFFICES ASSUME NEW t
               PROVE  /\ Val(t)[0] = Init(t[0])
                      /\ \A n \in Nat : Val(t)[n+1] = Update(t[n], t[n+1], Val(t)[n])
  OBVIOUS
<1>. DEFINE Step(a, n) == Update(t[n-1], t[n], a)
<1>2. NatInductiveDefHypothesis(Val(t), Init(t[0]), Step)
  BY DEF NatInductiveDefHypothesis, Val
<1>3. NatInductiveDefConclusion(Val(t), Init(t[0]), Step)
  BY <1>2, NatInductiveDef
<1>4. \A n \in Nat : Val(t)[n] = IF n = 0 THEN Init(t[0]) ELSE Step(Val(t)[n-1], n)
  BY <1>3 DEF NatInductiveDefConclusion
<1>. HIDE DEF Val
<1>5. \A n \in Nat : n+1 \in Nat /\ n+1 # 0 /\ (n+1)-1 = n  OBVIOUS
<1>. QED BY <1>4, <1>5, Isa

LEMMA HistoryOf == ASSUME NEW VARIABLE v PROVE \EE h : History(v, h)
<1>1. \EE c, t : Trace(v, c, t)  BY TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  Trace(v, c, t) => \EE h : History(v, h)
  <2>. DEFINE h == Val(t)[c]
              A == [v' # v /\ c' = c + 1 /\ t' = t]_<<c, t, v>>
  <2>1. c = 0 => c \in Nat  OBVIOUS
  <2>2. c = 0 /\ v = t[c] => HistoryInit(v, h)  BY ValDef DEF HistoryInit
  <2>3. c \in Nat /\ A => (c \in Nat)'  OBVIOUS
  <2>4. c \in Nat /\ A /\ v = t[c] /\ (v = t[c])' => [HistoryNext(v, h)]_<<h, v>>
    BY ValDef DEF HistoryNext
  <2>5. Trace(v, c, t) => History(v, h)
    BY <2>1, <2>2, <2>3, <2>4, PTL DEF Trace, History
  <2>. QED BY <2>5, EEIntro
<1>. QED BY <1>1, <1>2, EEElim

THEOREM HistoryExists_proved == \AA v : \EE h : History(v, h)
BY HistoryOf, AAIntro
=============================================================================
