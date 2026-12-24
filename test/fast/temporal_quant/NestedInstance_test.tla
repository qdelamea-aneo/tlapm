---- MODULE NestedInstance_test ----
(* ENABLED and WF under two levels of INSTANCE: NestedMid (and
   NestedMidPlain, which does not extend TLAPS) instantiate NestedInner,
   and are instantiated here.  The ENABLED of the innermost module keeps
   its meaning: ExpandENABLED rewrites it, the rules for \EE treat it as a
   state predicate, and a refinement is proved through both levels.
   (The false counterparts are the soundness tests *wrapper*_stest.) *)
EXTENDS TLAPS
VARIABLES x, v
R == INSTANCE NestedMid
P == INSTANCE NestedMidPlain

Flip == x' = ~x /\ v' = v
Spec == x \in BOOLEAN /\ v = FALSE /\ [][Flip]_<<x, v>> /\ WF_<<x, v>>(Flip)

(* the enabling condition, through two levels of INSTANCE *)
THEOREM Enabled == R!I(v)!En <=> x # ~x
BY ExpandENABLED DEF R!I!En, R!I!Flip

THEOREM EnabledPlain == P!I(v)!En <=> x # ~x
BY ExpandENABLED DEF P!I!En, P!I!Flip

(* the specification with v visible implements the one with q hidden *)
THEOREM Implements == Spec => R!H
<1>1. R!I(v)!En => ENABLED <<Flip>>_<<x, v>>
  BY ExpandENABLED DEF R!I!En, R!I!Flip, Flip
<1>2. <<Flip>>_<<x, v>> => <<x' = ~x /\ v' = v>>_<<x, v>>  BY DEF Flip
<1>3. ASSUME Spec PROVE R!H
  <2>1. x \in BOOLEAN  BY <1>3, PTL DEF Spec
  <2>2. v = FALSE  BY <1>3, PTL DEF Spec
  <2>3. [][x' = ~x /\ v' = v]_<<x, v>>  BY <1>3, PTL DEF Spec, Flip
  <2>4. <>[]R!I(v)!En => []<><<x' = ~x /\ v' = v>>_<<x, v>>
    BY <1>1, <1>2, <1>3, PTL DEF Spec
  <2> QED BY <2>1, <2>2, <2>3, <2>4, EEIntro
<1> QED BY <1>3, PTL

(* the same with the fairness condition of the instance cited by name *)
THEOREM ImplementsPlain == Spec => P!H
<1>1. P!I(v)!En => ENABLED <<Flip>>_<<x, v>>
  BY ExpandENABLED DEF P!I!En, P!I!Flip, Flip
<1>2. <<Flip>>_<<x, v>> => <<P!I(v)!Flip>>_<<x, v>>  BY DEF Flip, P!I!Flip
<1>3. [Flip]_<<x, v>> => [P!I(v)!Flip]_<<x, v>>  BY DEF Flip, P!I!Flip
<1>4. Spec => P!I(v)!Fair
  BY <1>1, <1>2, <1>3, PTL DEF Spec, P!I!Fair, P!I!En
<1>5. ASSUME Spec PROVE P!H
  <2>1. P!I(v)!Fair  BY <1>4, <1>5
  <2> QED BY <2>1, EEIntro DEF P!H
<1> QED BY <1>5

(* a property of the hidden specification, imported and re-proved *)
THEOREM Refines == Spec => []<><<TRUE>>_x
BY Implements, R!Live, PTL

THEOREM LivePlain == P!H => []<><<TRUE>>_x
<1>1. ASSUME NEW VARIABLE q PROVE P!I(q)!Fair => []<><<TRUE>>_x
  <2>1. P!I(q)!En
    <3>1. x # ~x  OBVIOUS
    <3> QED BY <3>1, ExpandENABLED DEF P!I!En, P!I!Flip
  <2>2. <<P!I(q)!Flip>>_<<x, q>> => <<TRUE>>_x  BY DEF P!I!Flip
  <2> QED BY <2>1, <2>2, PTL DEF P!I!Fair, P!I!En
<1> QED BY <1>1, EEElim DEF P!H
====
stderr: All [0-9]+ obligations proved
