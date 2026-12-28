--------------------------- MODULE AjoutSansDanger ---------------------------
(* Ajouter une variable auxiliaire ne change pas ce que dit la specification  *)
(* sur les autres variables : Spec <=> \EE a : Spec /\ (definition de a).     *)
EXTENDS QuizRefine

THEOREM AjoutHistorique ==
  ASSUME NEW VARIABLE last
  PROVE  Low(last)!Spec <=> \EE h : Low(last)!Spec /\ H!History(x, h)
<1>1. ASSUME NEW VARIABLE h
      PROVE  H!History(x, h) => (Low(last)!Spec => \EE g : Low(last)!Spec /\ H!History(x, g))
  <2>1. H!History(x, h) /\ Low(last)!Spec => Low(last)!Spec /\ H!History(x, h)  OBVIOUS
  <2>. QED  BY <2>1, EEIntro
<1>2. (\EE h : H!History(x, h))
        => (Low(last)!Spec => \EE g : Low(last)!Spec /\ H!History(x, g))
  BY <1>1, EEElim
<1>3. ASSUME NEW VARIABLE h PROVE Low(last)!Spec /\ H!History(x, h) => Low(last)!Spec
  OBVIOUS
<1>4. (\EE h : Low(last)!Spec /\ H!History(x, h)) => Low(last)!Spec  BY <1>3, EEElim
<1>. QED  BY <1>2, <1>4, HistoryExists, PTL

THEOREM AjoutProphetie ==
  ASSUME NEW VARIABLE last
  PROVE  Low(last)!Spec <=> \EE p : Low(last)!Spec /\ P!Prophecy(x, p)
<1>1. ASSUME NEW VARIABLE p
      PROVE  P!Prophecy(x, p) => (Low(last)!Spec => \EE g : Low(last)!Spec /\ P!Prophecy(x, g))
  <2>1. P!Prophecy(x, p) /\ Low(last)!Spec => Low(last)!Spec /\ P!Prophecy(x, p)  OBVIOUS
  <2>. QED  BY <2>1, EEIntro
<1>2. (\EE p : P!Prophecy(x, p))
        => (Low(last)!Spec => \EE g : Low(last)!Spec /\ P!Prophecy(x, g))
  BY <1>1, EEElim
<1>3. ASSUME NEW VARIABLE p PROVE Low(last)!Spec /\ P!Prophecy(x, p) => Low(last)!Spec
  OBVIOUS
<1>4. (\EE p : Low(last)!Spec /\ P!Prophecy(x, p)) => Low(last)!Spec  BY <1>3, EEElim
<1>. QED  BY <1>2, <1>4, ProphecyExists, PTL

THEOREM AjoutBegaiement ==
  ASSUME NEW VARIABLE last
  PROVE  Low(last)!Spec <=> \EE s : Low(last)!Spec /\ S!After(x, s)
<1>1. ASSUME NEW VARIABLE s
      PROVE  S!After(x, s) => (Low(last)!Spec => \EE g : Low(last)!Spec /\ S!After(x, g))
  <2>1. S!After(x, s) /\ Low(last)!Spec => Low(last)!Spec /\ S!After(x, s)  OBVIOUS
  <2>. QED  BY <2>1, EEIntro
<1>2. (\EE s : S!After(x, s))
        => (Low(last)!Spec => \EE g : Low(last)!Spec /\ S!After(x, g))
  BY <1>1, EEElim
<1>3. ASSUME NEW VARIABLE s PROVE Low(last)!Spec /\ S!After(x, s) => Low(last)!Spec
  OBVIOUS
<1>4. (\EE s : Low(last)!Spec /\ S!After(x, s)) => Low(last)!Spec  BY <1>3, EEElim
<1>. QED  BY <1>2, <1>4, StutterExists, PTL
==============================================================================
