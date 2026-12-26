----------------------------- MODULE AuxHistoryT ------------------------------
(* Theorem History for v = <<x1, ..., xn>>, n = 2..5 (generated).              *)
EXTENDS AuxHistory
HistA(v, h) == v' # v /\ h' = G(v, v', h)

LEMMA HistoryOf2 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2
                    PROVE  \EE h : Hist(<<x1, x2>>, h)
<1>1. \EE v : [](v = <<x1, x2>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2>>) => [](v = <<x1, x2>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2>>) => (\EE h : Hist(<<x1, x2>>, h))
  <2>1. \EE h : Hist(v, h)  BY History, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Hist(v, r) => ([](v = <<x1, x2>>) => \EE h : Hist(<<x1, x2>>, h))
    <3>1. v = <<x1, x2>> /\ (v = <<x1, x2>>)' /\ [HistA(v, r)]_<<r, v>>
            => [HistA(<<x1, x2>>, r)]_<<r, <<x1, x2>>>>
      BY DEF HistA
    <3>2. Hist(v, r) /\ [](v = <<x1, x2>>) => Hist(<<x1, x2>>, r)
      <4>1. v = <<x1, x2>> /\ r = F(v) => r = F(<<x1, x2>>)  OBVIOUS
      <4>. QED BY <3>1, <4>1, PTL DEF Hist, HistA
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE h : Hist(v, h)) => ([](v = <<x1, x2>>) => \EE h : Hist(<<x1, x2>>, h))
    BY <2>2, EEElim
  <2>. QED BY <2>1, <2>3, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM History2 == \AA x1, x2 : \EE h : Hist(<<x1, x2>>, h)
BY HistoryOf2, AAIntro

LEMMA HistoryOf3 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2, NEW VARIABLE x3
                    PROVE  \EE h : Hist(<<x1, x2, x3>>, h)
<1>1. \EE v : [](v = <<x1, x2, x3>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3>>) => [](v = <<x1, x2, x3>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3>>) => (\EE h : Hist(<<x1, x2, x3>>, h))
  <2>1. \EE h : Hist(v, h)  BY History, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Hist(v, r) => ([](v = <<x1, x2, x3>>) => \EE h : Hist(<<x1, x2, x3>>, h))
    <3>1. v = <<x1, x2, x3>> /\ (v = <<x1, x2, x3>>)' /\ [HistA(v, r)]_<<r, v>>
            => [HistA(<<x1, x2, x3>>, r)]_<<r, <<x1, x2, x3>>>>
      BY DEF HistA
    <3>2. Hist(v, r) /\ [](v = <<x1, x2, x3>>) => Hist(<<x1, x2, x3>>, r)
      <4>1. v = <<x1, x2, x3>> /\ r = F(v) => r = F(<<x1, x2, x3>>)  OBVIOUS
      <4>. QED BY <3>1, <4>1, PTL DEF Hist, HistA
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE h : Hist(v, h)) => ([](v = <<x1, x2, x3>>) => \EE h : Hist(<<x1, x2, x3>>, h))
    BY <2>2, EEElim
  <2>. QED BY <2>1, <2>3, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM History3 == \AA x1, x2, x3 : \EE h : Hist(<<x1, x2, x3>>, h)
BY HistoryOf3, AAIntro

LEMMA HistoryOf4 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2, NEW VARIABLE x3, NEW VARIABLE x4
                    PROVE  \EE h : Hist(<<x1, x2, x3, x4>>, h)
<1>1. \EE v : [](v = <<x1, x2, x3, x4>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4>>) => [](v = <<x1, x2, x3, x4>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4>>) => (\EE h : Hist(<<x1, x2, x3, x4>>, h))
  <2>1. \EE h : Hist(v, h)  BY History, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Hist(v, r) => ([](v = <<x1, x2, x3, x4>>) => \EE h : Hist(<<x1, x2, x3, x4>>, h))
    <3>1. v = <<x1, x2, x3, x4>> /\ (v = <<x1, x2, x3, x4>>)' /\ [HistA(v, r)]_<<r, v>>
            => [HistA(<<x1, x2, x3, x4>>, r)]_<<r, <<x1, x2, x3, x4>>>>
      BY DEF HistA
    <3>2. Hist(v, r) /\ [](v = <<x1, x2, x3, x4>>) => Hist(<<x1, x2, x3, x4>>, r)
      <4>1. v = <<x1, x2, x3, x4>> /\ r = F(v) => r = F(<<x1, x2, x3, x4>>)  OBVIOUS
      <4>. QED BY <3>1, <4>1, PTL DEF Hist, HistA
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE h : Hist(v, h)) => ([](v = <<x1, x2, x3, x4>>) => \EE h : Hist(<<x1, x2, x3, x4>>, h))
    BY <2>2, EEElim
  <2>. QED BY <2>1, <2>3, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM History4 == \AA x1, x2, x3, x4 : \EE h : Hist(<<x1, x2, x3, x4>>, h)
BY HistoryOf4, AAIntro

LEMMA HistoryOf5 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2, NEW VARIABLE x3, NEW VARIABLE x4, NEW VARIABLE x5
                    PROVE  \EE h : Hist(<<x1, x2, x3, x4, x5>>, h)
<1>1. \EE v : [](v = <<x1, x2, x3, x4, x5>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4, x5>>) => [](v = <<x1, x2, x3, x4, x5>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4, x5>>) => (\EE h : Hist(<<x1, x2, x3, x4, x5>>, h))
  <2>1. \EE h : Hist(v, h)  BY History, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Hist(v, r) => ([](v = <<x1, x2, x3, x4, x5>>) => \EE h : Hist(<<x1, x2, x3, x4, x5>>, h))
    <3>1. v = <<x1, x2, x3, x4, x5>> /\ (v = <<x1, x2, x3, x4, x5>>)' /\ [HistA(v, r)]_<<r, v>>
            => [HistA(<<x1, x2, x3, x4, x5>>, r)]_<<r, <<x1, x2, x3, x4, x5>>>>
      BY DEF HistA
    <3>2. Hist(v, r) /\ [](v = <<x1, x2, x3, x4, x5>>) => Hist(<<x1, x2, x3, x4, x5>>, r)
      <4>1. v = <<x1, x2, x3, x4, x5>> /\ r = F(v) => r = F(<<x1, x2, x3, x4, x5>>)  OBVIOUS
      <4>. QED BY <3>1, <4>1, PTL DEF Hist, HistA
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE h : Hist(v, h)) => ([](v = <<x1, x2, x3, x4, x5>>) => \EE h : Hist(<<x1, x2, x3, x4, x5>>, h))
    BY <2>2, EEElim
  <2>. QED BY <2>1, <2>3, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM History5 == \AA x1, x2, x3, x4, x5 : \EE h : Hist(<<x1, x2, x3, x4, x5>>, h)
BY HistoryOf5, AAIntro

================================================================================
