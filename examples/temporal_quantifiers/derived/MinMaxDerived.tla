--------------------------- MODULE MinMaxDerived ---------------------------
(***************************************************************************)
(* The example of Sections 1-3 of "Auxiliary Variables in TLA+" (Lamport   *)
(* and Merz), with a fairness condition added.  MinMax1 remembers the set  *)
(* y of all inputs, MinMax2 only their minimum and maximum.  Theorems:     *)
(*   AddHistory   Spec2(mi,ma) => \EE h : SpecH(mi,ma,h)                   *)
(*   DropHistory  (\EE h : SpecH(mi,ma,h)) => Spec2(mi,ma)                 *)
(*   Refines      (\EE mi, ma : Spec2(mi,ma)) => (\EE y : Spec1(y))        *)
(*   RefinesBack  the converse implication (no history variable needed)    *)
(* The hidden variables are parameters of all definitions and lemmas, so   *)
(* that the lemmas apply to the variables introduced by \EE elimination.   *)
(***************************************************************************)
EXTENDS Integers, TLAPS

CONSTANTS Lo, Hi, Both, None
ASSUME Dis == {Lo, Hi, Both, None} \cap Int = {}
VARIABLES x, turn                      \* the visible variables
I1(y)      == INSTANCE MinMax1
I2(mi, ma) == INSTANCE MinMax2 WITH min <- mi, max <- ma
Spec1(y)      == I1(y)!LSpec
Spec2(mi, ma) == I2(mi, ma)!LSpec
Infinity      == CHOOSE n : n \notin Int
MinusInfinity == CHOOSE n : n \notin (Int \cup {Infinity})

(* The history variable, from the library: h is the set of all inputs answered *)
Hs == INSTANCE AuxHistory WITH
        F <- LAMBDA u : {},
        G <- LAMBDA u, w, h : IF u[2] = "output" THEN h \cup {u[1]} ELSE h
InitH(mi,ma,h)     == I2(mi,ma)!Init /\ h = {}
InputNumH(mi,ma,h) == I2(mi,ma)!InputNum /\ h' = h
RespondH(mi,ma,h)  == I2(mi,ma)!Respond /\ h' = h \cup {x}
NextH(mi,ma,h)     == InputNumH(mi,ma,h) \/ RespondH(mi,ma,h)
SpecH(mi,ma,h)     == InitH(mi,ma,h) /\ [][NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>>
                      /\ I2(mi,ma)!Fair   \* unchanged, as in Section 3.5

Inv(mi,ma,h) ==
  /\ turn \in {"input", "output"}
  /\ turn = "output" => x \in Int
  /\ h \subseteq Int
  /\ IF h = {} THEN mi = Infinity /\ ma = MinusInfinity
               ELSE /\ mi \in h /\ ma \in h
                    /\ \A s \in h : mi =< s /\ s =< ma
-----------------------------------------------------------------------------
LEMMA Infs == Infinity \notin Int /\ MinusInfinity \notin Int /\ Infinity # MinusInfinity
<1>1. \E n : n \notin Int  BY NoSetContainsEverything
<1>2. \E n : n \notin (Int \cup {Infinity})  BY NoSetContainsEverything
<1>3. Infinity \notin Int  BY <1>1 DEF Infinity
<1>4. MinusInfinity \notin (Int \cup {Infinity})
  <2>. DEFINE P(n) == n \notin (Int \cup {Infinity})
  <2>1. \E n : P(n)  BY <1>2
  <2>. HIDE DEF P
  <2>2. P(CHOOSE n : P(n))  BY <2>1
  <2>. QED BY <2>2 DEF P, MinusInfinity
<1>. QED BY <1>3, <1>4

LEMMA InfEq == ASSUME NEW VARIABLE mi, NEW VARIABLE ma
               PROVE  I2(mi,ma)!Infinity = Infinity /\ I2(mi,ma)!MinusInfinity = MinusInfinity
  BY DEF I2!Infinity, Infinity, I2!MinusInfinity, MinusInfinity
LEMMA SetMin == ASSUME NEW T, T \subseteq Int, NEW m \in T, \A s \in T : m =< s
                PROVE  (CHOOSE t \in T : \A s \in T : t =< s) = m
  OBVIOUS
LEMMA SetMax == ASSUME NEW T, T \subseteq Int, NEW m \in T, \A s \in T : m >= s
                PROVE  (CHOOSE t \in T : \A s \in T : t >= s) = m
  OBVIOUS
-----------------------------------------------------------------------------
(* Action-level lemmas, parametrised by the flexible variable h *)
LEMMA StepInv == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h, Inv(mi,ma,h), [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>> PROVE Inv(mi,ma,h)'
<1>1. CASE UNCHANGED <<I2(mi,ma)!vars, h>>  BY <1>1 DEF Inv, I2!vars
<1>2. CASE InputNumH(mi,ma,h)  BY <1>2 DEF Inv, InputNumH, I2!InputNum
<1>3. CASE RespondH(mi,ma,h)
  <2>. USE <1>3 DEF RespondH, I2!Respond, Inv
  <2>1. CASE h = {}  BY <2>1, Infs, InfEq DEF I2!IsLeq, I2!IsGeq
  <2>2. CASE h # {}  BY <2>2, Infs, InfEq DEF I2!IsLeq, I2!IsGeq
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, <1>3 DEF NextH

LEMMA StepRef == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h, Inv(mi,ma,h), Inv(mi,ma,h)', [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>>
                 PROVE  [I1(h)!Next]_(I1(h)!vars)
<1>1. CASE UNCHANGED <<I2(mi,ma)!vars, h>>  BY <1>1 DEF I2!vars, I1!vars
<1>2. CASE InputNumH(mi,ma,h)
  BY <1>2 DEF InputNumH, I2!InputNum, I1!Next, I1!InputNum
<1>3. CASE RespondH(mi,ma,h)
  <2>. USE <1>3 DEF RespondH, I2!Respond, Inv
  <2>1. h' # {} /\ h' \subseteq Int  OBVIOUS
  <2>2. I1(h)!setMin(h') = mi'  BY <2>1, SetMin DEF I1!setMin
  <2>3. I1(h)!setMax(h') = ma'
    <3>1. ma' \in h' /\ \A s \in h' : ma' >= s  BY <2>1
    <3>. HIDE <1>3 
    <3>. QED BY <2>1, <3>1, SetMax DEF I1!setMax
  <2>. QED BY <2>2, <2>3 DEF I1!Next, I1!Respond
<1>. QED BY <1>1, <1>2, <1>3 DEF NextH
-----------------------------------------------------------------------------
LEMMA InvH == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h
              PROVE  SpecH(mi,ma,h) => []Inv(mi,ma,h)
<1>1. InitH(mi,ma,h) => Inv(mi,ma,h)  BY InfEq DEF InitH, I2!Init, Inv
<1>2. Inv(mi,ma,h) /\ [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>> => Inv(mi,ma,h)'  BY StepInv, PTL
<1>. QED BY <1>1, <1>2, PTL DEF SpecH

LEMMA EnRef == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h
               PROVE  I1(h)!En => I2(mi,ma)!En
<1>1. I1(h)!En => turn = "output"  BY ExpandENABLED DEF I1!En, I1!Respond, I1!vars
<1>2. turn = "output" => I2(mi,ma)!En  BY ExpandENABLED DEF I2!En, I2!Respond, I2!vars
<1>. QED BY <1>1, <1>2

LEMMA RefH == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h
              PROVE  SpecH(mi,ma,h) => Spec1(h)
<1>1. InitH(mi,ma,h) => I1(h)!Init  BY DEF InitH, I2!Init, I1!Init
<1>2. Inv(mi,ma,h) /\ Inv(mi,ma,h)' /\ [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>>
        => [I1(h)!Next]_(I1(h)!vars)
  BY StepRef, PTL
<1>3. [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>> /\ [I1(h)!Next]_(I1(h)!vars)
      /\ <<I2(mi,ma)!Respond>>_(I2(mi,ma)!vars)
      => <<I1(h)!Respond>>_(I1(h)!vars)
  BY DEF NextH, InputNumH, RespondH, I2!InputNum, I2!Respond, I2!vars, I1!Next, I1!InputNum, I1!vars
<1>. QED BY <1>1, <1>2, <1>3, InvH, EnRef, PTL
        DEF SpecH, Spec1, I1!LSpec, I1!Spec, I1!Fair, I1!En, I2!Fair, I2!En
-----------------------------------------------------------------------------
LEMMA AddRec == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE v, NEW VARIABLE h
                PROVE  [](v = I2(mi,ma)!vars) /\ Spec2(mi,ma) /\ Hs!Hist(v, h)
                         => SpecH(mi,ma,h)
<1>1. /\ v = I2(mi,ma)!vars /\ (v = I2(mi,ma)!vars)'
      /\ [I2(mi,ma)!Next]_(I2(mi,ma)!vars)
      /\ [v' # v /\ h' = IF v[2] = "output" THEN h \cup {v[1]} ELSE h]_<<h, v>>
      => [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>>
  BY DEF I2!Next, NextH, InputNumH, RespondH, I2!InputNum, I2!Respond, I2!vars
<1>. QED BY <1>1, PTL DEF Spec2, I2!LSpec, I2!Spec, Hs!Hist, SpecH, InitH

LEMMA DropRec == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h
                 PROVE  SpecH(mi,ma,h) => Spec2(mi,ma)
<1>1. [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>> => [I2(mi,ma)!Next]_(I2(mi,ma)!vars)
  BY DEF NextH, InputNumH, RespondH, I2!Next
<1>. QED BY <1>1, PTL DEF SpecH, InitH, Spec2, I2!LSpec, I2!Spec

THEOREM AddHistory == ASSUME NEW VARIABLE mi, NEW VARIABLE ma
                      PROVE  Spec2(mi,ma) => \EE g : SpecH(mi,ma,g)
<1>1. \EE v : [](v = I2(mi,ma)!vars)
  <2>1. ASSUME NEW VARIABLE v PROVE [](v = I2(mi,ma)!vars) => [](v = I2(mi,ma)!vars)  OBVIOUS
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE v
      PROVE  [](v = I2(mi,ma)!vars) => (Spec2(mi,ma) => \EE g : SpecH(mi,ma,g))
  <2>1. \EE h : Hs!Hist(v, h)  BY Hs!History, AAElim
  <2>2. ASSUME NEW VARIABLE h
        PROVE  Hs!Hist(v, h) => ([](v = I2(mi,ma)!vars)
                 => (Spec2(mi,ma) => \EE g : SpecH(mi,ma,g)))
    <3>1. Hs!Hist(v, h) /\ [](v = I2(mi,ma)!vars) /\ Spec2(mi,ma) => SpecH(mi,ma,h)
      BY AddRec, PTL
    <3>. QED BY <3>1, EEIntro
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, <1>2, EEElim

THEOREM DropHistory == ASSUME NEW VARIABLE mi, NEW VARIABLE ma
                       PROVE  (\EE h : SpecH(mi,ma,h)) => Spec2(mi,ma)
<1>1. ASSUME NEW VARIABLE h PROVE SpecH(mi,ma,h) => Spec2(mi,ma)  BY DropRec, PTL
<1>. QED BY <1>1, EEElim

THEOREM Refines == (\EE mi, ma : Spec2(mi,ma)) => \EE y : Spec1(y)
<1>1. ASSUME NEW VARIABLE mi, NEW VARIABLE ma, Spec2(mi,ma)
      PROVE  \EE y : Spec1(y)
  <2>1. \EE g : SpecH(mi,ma,g)  BY <1>1, AddHistory, PTL
  <2>2. ASSUME NEW VARIABLE h, SpecH(mi,ma,h) PROVE \EE y : Spec1(y)
    <3>1. Spec1(h)  BY <2>2, RefH, PTL
    <3>. QED BY <3>1, EEIntro
  <2>. QED BY <2>1, <2>2, EEElim
<1>. QED BY <1>1, EEElim
-----------------------------------------------------------------------------
(* The converse: here the hidden variables are state functions of y.       *)
minbar(y) == IF y = {} THEN Infinity      ELSE I1(y)!setMin(y)
maxbar(y) == IF y = {} THEN MinusInfinity ELSE I1(y)!setMax(y)
Inv1(y) == /\ turn \in {"input", "output"}
           /\ turn = "output" => x \in Int
           /\ y \subseteq Int
           /\ y # {} => \E lo, hi \in y : \A s \in y : lo =< s /\ s =< hi

LEMMA BoundsAdd ==
  ASSUME NEW S, S \subseteq Int, NEW i \in Int,
         S # {} => \E lo, hi \in S : \A s \in S : lo =< s /\ s =< hi
  PROVE  \E lo, hi \in S \cup {i} : \A s \in S \cup {i} : lo =< s /\ s =< hi
<1>1. CASE S = {}  BY <1>1
<1>2. CASE S # {}
  <2>1. PICK lo \in S, hi \in S : \A s \in S : lo =< s /\ s =< hi  BY <1>2
  <2>. DEFINE l == IF i < lo THEN i ELSE lo
              g == IF i > hi THEN i ELSE hi
  <2>2. l \in S \cup {i} /\ g \in S \cup {i}  OBVIOUS
  <2>3. \A s \in S \cup {i} : l =< s /\ s =< g  BY <2>1
  <2>. HIDE DEF l, g
  <2>. QED BY <2>2, <2>3
<1>. QED BY <1>1, <1>2

LEMMA Inv1Ok == ASSUME NEW VARIABLE y PROVE Spec1(y) => []Inv1(y)
<1>1. I1(y)!Init => Inv1(y)  BY DEF I1!Init, Inv1
<1>2. Inv1(y) /\ [I1(y)!Next]_(I1(y)!vars) => Inv1(y)'
  <2>. SUFFICES ASSUME Inv1(y), [I1(y)!Next]_(I1(y)!vars) PROVE Inv1(y)'  OBVIOUS
  <2>1. CASE UNCHANGED I1(y)!vars  BY <2>1 DEF Inv1, I1!vars
  <2>2. CASE I1(y)!InputNum  BY <2>2 DEF Inv1, I1!InputNum
  <2>3. CASE I1(y)!Respond
    <3>. USE <2>3 DEF Inv1, I1!Respond
    <3>1. y' = y \cup {x} /\ x \in Int /\ y \subseteq Int  OBVIOUS
    <3>2. \E lo, hi \in y' : \A s \in y' : lo =< s /\ s =< hi  BY <3>1, BoundsAdd
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2, <2>3 DEF I1!Next
<1>. QED BY <1>1, <1>2, PTL DEF Spec1, I1!LSpec, I1!Spec

LEMMA MinMaxOf == ASSUME NEW VARIABLE y, NEW T, T \subseteq Int, NEW lo \in T, NEW hi \in T,
                         \A s \in T : lo =< s /\ s =< hi
                  PROVE  I1(y)!setMin(T) = lo /\ I1(y)!setMax(T) = hi
<1>1. \A s \in T : lo =< s  OBVIOUS
<1>2. \A s \in T : hi >= s  OBVIOUS
<1>3. I1(y)!setMin(T) = lo  BY <1>1, SetMin DEF I1!setMin
<1>4. I1(y)!setMax(T) = hi  BY <1>2, SetMax DEF I1!setMax
<1>. QED BY <1>3, <1>4

LEMMA StepBack == ASSUME NEW VARIABLE y, NEW VARIABLE mi, NEW VARIABLE ma,
                         Inv1(y), Inv1(y)', mi = minbar(y), (mi = minbar(y))', ma = maxbar(y), (ma = maxbar(y))',
                         I1(y)!Respond
                  PROVE  I2(mi,ma)!Respond
<1>. USE DEF I1!Respond, Inv1, minbar, maxbar
<1>0. y' \subseteq Int /\ y' # {} /\ x \in y'  OBVIOUS
<1>1. PICK l1 \in y', h1 \in y' : \A s \in y' : l1 =< s /\ s =< h1  BY <1>0
<1>2. I1(y)!setMin(y') = l1 /\ I1(y)!setMax(y') = h1  BY <1>0, <1>1, MinMaxOf
<1>3. mi' = l1 /\ ma' = h1  BY <1>0, <1>2 DEF I1!setMin, I1!setMax
<1>4. x' = IF x = ma' THEN IF x = mi' THEN Both ELSE Hi
                      ELSE IF x = mi' THEN Lo   ELSE None
  BY <1>2, <1>3
<1>5. mi' = IF I2(mi,ma)!IsLeq(x, mi) THEN x ELSE mi
  <2>1. CASE y = {}  BY <2>1, <1>0, <1>1, <1>3, InfEq DEF I2!IsLeq
  <2>2. CASE y # {}
    <3>1. PICK lo \in y, hi \in y : \A s \in y : lo =< s /\ s =< hi  BY <2>2
    <3>2. mi = lo  BY <2>2, <3>1, MinMaxOf
    <3>. QED BY <3>1, <3>2, <1>0, <1>1, <1>3, Infs, InfEq DEF I2!IsLeq
  <2>. QED BY <2>1, <2>2
<1>6. ma' = IF I2(mi,ma)!IsGeq(x, ma) THEN x ELSE ma
  <2>1. CASE y = {}  BY <2>1, <1>0, <1>1, <1>3, InfEq DEF I2!IsGeq
  <2>2. CASE y # {}
    <3>1. PICK lo \in y, hi \in y : \A s \in y : lo =< s /\ s =< hi  BY <2>2
    <3>2. ma = hi  BY <2>2, <3>1, MinMaxOf
    <3>. QED BY <3>1, <3>2, <1>0, <1>1, <1>3, Infs, InfEq DEF I2!IsGeq
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>4, <1>5, <1>6 DEF I2!Respond

LEMMA RefBack == ASSUME NEW VARIABLE y, NEW VARIABLE mi, NEW VARIABLE ma
                 PROVE  Spec1(y) /\ [](mi = minbar(y)) /\ [](ma = maxbar(y)) => Spec2(mi,ma)
<1>1. I1(y)!Init /\ mi = minbar(y) /\ ma = maxbar(y) => I2(mi,ma)!Init
  BY InfEq DEF I1!Init, I2!Init, minbar, maxbar
<1>. DEFINE B == mi = minbar(y) /\ ma = maxbar(y)
<1>2. Inv1(y) /\ Inv1(y)' /\ B /\ B' /\ I1(y)!Respond => I2(mi,ma)!Respond
  BY StepBack, PTL
<1>3. B /\ B' /\ I1(y)!InputNum => I2(mi,ma)!InputNum
  BY DEF I1!InputNum, I2!InputNum, minbar, maxbar, I1!setMin, I1!setMax
<1>4. B /\ B' /\ UNCHANGED I1(y)!vars => UNCHANGED I2(mi,ma)!vars
  BY DEF I1!vars, I2!vars, minbar, maxbar, I1!setMin, I1!setMax
<1>5. I1(y)!Respond => turn' # turn  BY DEF I1!Respond
<1>6. turn' # turn => I2(mi,ma)!vars' # I2(mi,ma)!vars  BY DEF I2!vars
<1>7. I2(mi,ma)!En => I1(y)!En
  <2>1. I2(mi,ma)!En => turn = "output"  BY ExpandENABLED DEF I2!En, I2!Respond, I2!vars
  <2>2. turn = "output" => I1(y)!En  BY ExpandENABLED DEF I1!En, I1!Respond, I1!vars
  <2>. QED BY <2>1, <2>2
<1>8. Inv1(y) /\ Inv1(y)' /\ B /\ B' /\ [I1(y)!Next]_(I1(y)!vars) => [I2(mi,ma)!Next]_(I2(mi,ma)!vars)
  <2>. HIDE DEF B
  <2>. QED BY <1>2, <1>3, <1>4 DEF I1!Next, I2!Next
<1>9. Inv1(y) /\ Inv1(y)' /\ B /\ B' /\ <<I1(y)!Respond>>_(I1(y)!vars)
      => <<I2(mi,ma)!Respond>>_(I2(mi,ma)!vars)
  <2>. HIDE DEF B
  <2>. QED BY <1>2, <1>5, <1>6
<1>. QED BY <1>1, <1>7, <1>8, <1>9, Inv1Ok, PTL
        DEF Spec1, I1!LSpec, I1!Spec, I1!Fair, I1!En, Spec2, I2!LSpec, I2!Spec, I2!Fair, I2!En

THEOREM RefinesBack == (\EE y : Spec1(y)) => \EE mi, ma : Spec2(mi,ma)
<1>1. ASSUME NEW VARIABLE y PROVE Spec1(y) => \EE mi, ma : Spec2(mi,ma)
  <2>1. ASSUME NEW VARIABLE mi, NEW VARIABLE ma
        PROVE  Spec1(y) /\ [](mi = minbar(y)) /\ [](ma = maxbar(y)) => Spec2(mi,ma)
    BY RefBack, PTL
  <2>. QED BY <2>1, EEIntro
<1>. QED BY <1>1, EEElim

COROLLARY SameVisibleBehaviors == (\EE mi, ma : Spec2(mi,ma)) <=> (\EE y : Spec1(y))
BY Refines, RefinesBack
=============================================================================
