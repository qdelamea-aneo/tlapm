----------------------------- MODULE AuxProphecyT -----------------------------
(* Theorem ProphecyArray for v = <<x1, ..., xn>>, n = 2..5 (generated).        *)
EXTENDS AuxProphecy
PossibleA(v) == \A d \in D : C(d, v, v') => \E i \in Pi : P(d, i, v, v')

LEMMA ProphecyArrayOf2 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2
                          PROVE  Possible(<<x1, x2>>) => \EE p : Array(<<x1, x2>>, p)
<1>1. \EE v : [](v = <<x1, x2>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2>>) => [](v = <<x1, x2>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2>>) => (Possible(<<x1, x2>>) => \EE p : Array(<<x1, x2>>, p))
  <2>1. Possible(v) => \EE p : Array(v, p)  BY ProphecyArray, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Array(v, r) => ([](v = <<x1, x2>>) => \EE p : Array(<<x1, x2>>, p))
    <3>1. v = <<x1, x2>> /\ (v = <<x1, x2>>)' /\ [Next(v, r)]_<<r, v>>
            => [Next(<<x1, x2>>, r)]_<<r, <<x1, x2>>>>
      BY DEF Next
    <3>2. Array(v, r) /\ [](v = <<x1, x2>>) => Array(<<x1, x2>>, r)
      BY <3>1, PTL DEF Array
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE p : Array(v, p)) => ([](v = <<x1, x2>>) => \EE p : Array(<<x1, x2>>, p))
    BY <2>2, EEElim
  <2>4. [](v = <<x1, x2>>) /\ Possible(<<x1, x2>>) => Possible(v)
    <3>1. v = <<x1, x2>> /\ (v = <<x1, x2>>)' /\ [PossibleA(<<x1, x2>>)]_<<x1, x2>> => [PossibleA(v)]_v
      BY DEF PossibleA
    <3>. QED BY <3>1, PTL DEF Possible, PossibleA
  <2>. QED BY <2>1, <2>3, <2>4, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM ProphecyArray2 == \AA x1, x2 : Possible(<<x1, x2>>) => \EE p : Array(<<x1, x2>>, p)
BY ProphecyArrayOf2, AAIntro

LEMMA ProphecyArrayOf3 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2, NEW VARIABLE x3
                          PROVE  Possible(<<x1, x2, x3>>) => \EE p : Array(<<x1, x2, x3>>, p)
<1>1. \EE v : [](v = <<x1, x2, x3>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3>>) => [](v = <<x1, x2, x3>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3>>) => (Possible(<<x1, x2, x3>>) => \EE p : Array(<<x1, x2, x3>>, p))
  <2>1. Possible(v) => \EE p : Array(v, p)  BY ProphecyArray, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Array(v, r) => ([](v = <<x1, x2, x3>>) => \EE p : Array(<<x1, x2, x3>>, p))
    <3>1. v = <<x1, x2, x3>> /\ (v = <<x1, x2, x3>>)' /\ [Next(v, r)]_<<r, v>>
            => [Next(<<x1, x2, x3>>, r)]_<<r, <<x1, x2, x3>>>>
      BY DEF Next
    <3>2. Array(v, r) /\ [](v = <<x1, x2, x3>>) => Array(<<x1, x2, x3>>, r)
      BY <3>1, PTL DEF Array
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE p : Array(v, p)) => ([](v = <<x1, x2, x3>>) => \EE p : Array(<<x1, x2, x3>>, p))
    BY <2>2, EEElim
  <2>4. [](v = <<x1, x2, x3>>) /\ Possible(<<x1, x2, x3>>) => Possible(v)
    <3>1. v = <<x1, x2, x3>> /\ (v = <<x1, x2, x3>>)' /\ [PossibleA(<<x1, x2, x3>>)]_<<x1, x2, x3>> => [PossibleA(v)]_v
      BY DEF PossibleA
    <3>. QED BY <3>1, PTL DEF Possible, PossibleA
  <2>. QED BY <2>1, <2>3, <2>4, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM ProphecyArray3 == \AA x1, x2, x3 : Possible(<<x1, x2, x3>>) => \EE p : Array(<<x1, x2, x3>>, p)
BY ProphecyArrayOf3, AAIntro

LEMMA ProphecyArrayOf4 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2, NEW VARIABLE x3, NEW VARIABLE x4
                          PROVE  Possible(<<x1, x2, x3, x4>>) => \EE p : Array(<<x1, x2, x3, x4>>, p)
<1>1. \EE v : [](v = <<x1, x2, x3, x4>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4>>) => [](v = <<x1, x2, x3, x4>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4>>) => (Possible(<<x1, x2, x3, x4>>) => \EE p : Array(<<x1, x2, x3, x4>>, p))
  <2>1. Possible(v) => \EE p : Array(v, p)  BY ProphecyArray, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Array(v, r) => ([](v = <<x1, x2, x3, x4>>) => \EE p : Array(<<x1, x2, x3, x4>>, p))
    <3>1. v = <<x1, x2, x3, x4>> /\ (v = <<x1, x2, x3, x4>>)' /\ [Next(v, r)]_<<r, v>>
            => [Next(<<x1, x2, x3, x4>>, r)]_<<r, <<x1, x2, x3, x4>>>>
      BY DEF Next
    <3>2. Array(v, r) /\ [](v = <<x1, x2, x3, x4>>) => Array(<<x1, x2, x3, x4>>, r)
      BY <3>1, PTL DEF Array
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE p : Array(v, p)) => ([](v = <<x1, x2, x3, x4>>) => \EE p : Array(<<x1, x2, x3, x4>>, p))
    BY <2>2, EEElim
  <2>4. [](v = <<x1, x2, x3, x4>>) /\ Possible(<<x1, x2, x3, x4>>) => Possible(v)
    <3>1. v = <<x1, x2, x3, x4>> /\ (v = <<x1, x2, x3, x4>>)' /\ [PossibleA(<<x1, x2, x3, x4>>)]_<<x1, x2, x3, x4>> => [PossibleA(v)]_v
      BY DEF PossibleA
    <3>. QED BY <3>1, PTL DEF Possible, PossibleA
  <2>. QED BY <2>1, <2>3, <2>4, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM ProphecyArray4 == \AA x1, x2, x3, x4 : Possible(<<x1, x2, x3, x4>>) => \EE p : Array(<<x1, x2, x3, x4>>, p)
BY ProphecyArrayOf4, AAIntro

LEMMA ProphecyArrayOf5 == ASSUME NEW VARIABLE x1, NEW VARIABLE x2, NEW VARIABLE x3, NEW VARIABLE x4, NEW VARIABLE x5
                          PROVE  Possible(<<x1, x2, x3, x4, x5>>) => \EE p : Array(<<x1, x2, x3, x4, x5>>, p)
<1>1. \EE v : [](v = <<x1, x2, x3, x4, x5>>)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4, x5>>) => [](v = <<x1, x2, x3, x4, x5>>)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v PROVE [](v = <<x1, x2, x3, x4, x5>>) => (Possible(<<x1, x2, x3, x4, x5>>) => \EE p : Array(<<x1, x2, x3, x4, x5>>, p))
  <2>1. Possible(v) => \EE p : Array(v, p)  BY ProphecyArray, AAElim
  <2>2. ASSUME NEW VARIABLE r
        PROVE  Array(v, r) => ([](v = <<x1, x2, x3, x4, x5>>) => \EE p : Array(<<x1, x2, x3, x4, x5>>, p))
    <3>1. v = <<x1, x2, x3, x4, x5>> /\ (v = <<x1, x2, x3, x4, x5>>)' /\ [Next(v, r)]_<<r, v>>
            => [Next(<<x1, x2, x3, x4, x5>>, r)]_<<r, <<x1, x2, x3, x4, x5>>>>
      BY DEF Next
    <3>2. Array(v, r) /\ [](v = <<x1, x2, x3, x4, x5>>) => Array(<<x1, x2, x3, x4, x5>>, r)
      BY <3>1, PTL DEF Array
    <3>. QED BY <3>2, EEIntro
  <2>3. (\EE p : Array(v, p)) => ([](v = <<x1, x2, x3, x4, x5>>) => \EE p : Array(<<x1, x2, x3, x4, x5>>, p))
    BY <2>2, EEElim
  <2>4. [](v = <<x1, x2, x3, x4, x5>>) /\ Possible(<<x1, x2, x3, x4, x5>>) => Possible(v)
    <3>1. v = <<x1, x2, x3, x4, x5>> /\ (v = <<x1, x2, x3, x4, x5>>)' /\ [PossibleA(<<x1, x2, x3, x4, x5>>)]_<<x1, x2, x3, x4, x5>> => [PossibleA(v)]_v
      BY DEF PossibleA
    <3>. QED BY <3>1, PTL DEF Possible, PossibleA
  <2>. QED BY <2>1, <2>3, <2>4, PTL
<1>. QED BY <1>1, <1>2, EEElim
THEOREM ProphecyArray5 == \AA x1, x2, x3, x4, x5 : Possible(<<x1, x2, x3, x4, x5>>) => \EE p : Array(<<x1, x2, x3, x4, x5>>, p)
BY ProphecyArrayOf5, AAIntro

================================================================================
