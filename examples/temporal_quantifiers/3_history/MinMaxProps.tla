---------------------------- MODULE MinMaxProps ----------------------------
(***************************************************************************)
(* Recovering properties.  A safety and a liveness property of the visible *)
(* variables are proved for the high-level specification, with the help of *)
(* its internal variable y, and transferred to the low-level one through   *)
(* the refinement.  Then a property is recovered through the history       *)
(* variable alone (Section 3 of "Auxiliary Variables in TLA+").            *)
(***************************************************************************)
EXTENDS MinMaxRefine

LowSpec  == \EE mi, ma : Spec2(mi,ma)
HighSpec == \EE y : Spec1(y)

(* Safety.  After an answer Hi or Lo the answer Both is never given again. *)
(* This needs the four answers to be different, which MinMax1 does not     *)
(* assume (its proof uses only that they are not integers).                *)
Different == Both \notin {Lo, Hi, None} /\ None \notin {Lo, Hi}
SafeProp  == Different => []( x \in {Lo, Hi} => [](x # Both) )

(* Liveness.  Every input is answered.                                     *)
LiveProp == \A i \in Int : (turn = "output" /\ x = i)
                              ~> (turn = "input" /\ x \in {Lo, Hi, Both, None})
-----------------------------------------------------------------------------
Two(y)  == \E a, b \in y : a # b
Inv2(y) == /\ x \in {Lo, Hi} => Two(y)
           /\ x = Both => \A a, b \in y : a = b

LEMMA HighSafe == ASSUME NEW VARIABLE y PROVE Spec1(y) => SafeProp
<1>1. ASSUME Different PROVE Spec1(y) => []( x \in {Lo, Hi} => [](x # Both) )
  <2>1. I1(y)!Init => Inv2(y)  BY <1>1 DEF I1!Init, Inv2, Different
  <2>2. Inv1(y) /\ Inv2(y) /\ [I1(y)!Next]_(I1(y)!vars) => Inv2(y)'
    <3>. SUFFICES ASSUME Inv1(y), Inv2(y), [I1(y)!Next]_(I1(y)!vars) PROVE Inv2(y)'  OBVIOUS
    <3>1. CASE UNCHANGED I1(y)!vars  BY <3>1 DEF Inv2, Two, I1!vars
    <3>2. CASE I1(y)!InputNum  BY <3>2, Dis DEF Inv2, I1!InputNum
    <3>3. CASE I1(y)!Respond
      <4>1. x \in Int /\ y' = y \cup {x} /\ y' \subseteq Int  BY <3>3 DEF I1!Respond, Inv1
      <4>2. PICK l \in y', g \in y' : \A s \in y' : l =< s /\ s =< g
        BY <4>1, BoundsAdd DEF Inv1
      <4>3. I1(y)!setMin(y') = l /\ I1(y)!setMax(y') = g  BY <4>1, <4>2, MinMaxOf
      <4>4. x' = IF x = g THEN IF x = l THEN Both ELSE Hi
                          ELSE IF x = l THEN Lo   ELSE None
        BY <3>3, <4>3 DEF I1!Respond
      <4>5. x' \in {Lo, Hi} => l # g  BY <1>1, <4>4 DEF Different
      <4>6. x' = Both => l = g  BY <1>1, <4>4 DEF Different
      <4>. QED BY <4>1, <4>2, <4>5, <4>6 DEF Inv2, Two
    <3>. QED BY <3>1, <3>2, <3>3 DEF I1!Next
  <2>3. Two(y) /\ [I1(y)!Next]_(I1(y)!vars) => Two(y)'
    BY DEF Two, I1!Next, I1!InputNum, I1!Respond, I1!vars
  <2>4. Inv2(y) /\ x \in {Lo, Hi} => Two(y)  BY DEF Inv2
  <2>5. Inv2(y) /\ Two(y) => x # Both  BY DEF Inv2, Two
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, Inv1Ok, PTL DEF Spec1, I1!LSpec, I1!Spec
<1>. QED BY <1>1 DEF SafeProp

LEMMA HighLive == ASSUME NEW VARIABLE y PROVE Spec1(y) => LiveProp
<1>1. ASSUME NEW i, i \in Int     \* not NEW i \in Int: PTL would lose the steps below
      PROVE  Spec1(y) => ((turn = "output" /\ x = i) ~> (turn = "input" /\ x \in {Lo, Hi, Both, None}))
  <2>. DEFINE P == turn = "output" /\ x = i
              Q == turn = "input" /\ x \in {Lo, Hi, Both, None}
  <2>1. P /\ [I1(y)!Next]_(I1(y)!vars) => P' \/ Q'
    BY DEF I1!Next, I1!InputNum, I1!Respond, I1!vars
  <2>2. P /\ <<I1(y)!Respond>>_(I1(y)!vars) => Q'  BY DEF I1!Respond
  <2>3. P => I1(y)!En  BY ExpandENABLED DEF I1!En, I1!Respond, I1!vars
  <2>. HIDE DEF P, Q
  <2>4. Spec1(y) => (P ~> Q)
    BY <2>1, <2>2, <2>3, PTL DEF Spec1, I1!LSpec, I1!Spec, I1!Fair, I1!En
  <2>. QED BY <2>4 DEF P, Q
<1>. QED BY <1>1 DEF LiveProp
-----------------------------------------------------------------------------
(* The transfer: one step per property and per level.                      *)
THEOREM HighProps == HighSpec => SafeProp /\ LiveProp
<1>1. ASSUME NEW VARIABLE y PROVE Spec1(y) => SafeProp /\ LiveProp
  BY HighSafe, HighLive, PTL
<1>. QED BY <1>1, EEElim

THEOREM LowProps == LowSpec => SafeProp /\ LiveProp
BY Refines, HighProps DEF LowSpec, HighSpec

(* The same without hiding on the low level.                               *)
THEOREM LowPropsOpen == ASSUME NEW VARIABLE mi, NEW VARIABLE ma
                        PROVE  Spec2(mi,ma) => SafeProp /\ LiveProp
<1>1. Spec2(mi,ma) => LowSpec
  <2>1. ASSUME Spec2(mi,ma) PROVE \EE m1, m2 : Spec2(m1,m2)  BY <2>1, EEIntro
  <2>. QED BY <2>1 DEF LowSpec
<1>. QED BY <1>1, LowProps
-----------------------------------------------------------------------------
(* Recovering a property of the low-level variables through h.             *)
Ordered(mi,ma) == mi \in Int /\ ma \in Int => mi =< ma

THEOREM Recovered == ASSUME NEW VARIABLE mi, NEW VARIABLE ma
                     PROVE  Spec2(mi,ma) => []Ordered(mi,ma)
<1>1. ASSUME NEW VARIABLE h PROVE SpecH(mi,ma,h) => []Ordered(mi,ma)
  <2>1. Inv(mi,ma,h) => Ordered(mi,ma)  BY Infs DEF Inv, Ordered
  <2>. QED BY <2>1, InvH, PTL
<1>2. Spec2(mi,ma) => \EE g : SpecH(mi,ma,g)  BY AddHistory, PTL
<1>. QED BY <1>1, <1>2, EEElim

(* Fairness on the subaction with the history variable, formula (3.3) of   *)
(* the paper, is equivalent to the unchanged fairness condition.           *)
THEOREM FairnessH ==
  ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h
  PROVE  InitH(mi,ma,h) /\ [][NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>>
         => (I2(mi,ma)!Fair <=> WF_<<I2(mi,ma)!vars, h>>(RespondH(mi,ma,h)))
<1>1. [NextH(mi,ma,h)]_<<I2(mi,ma)!vars, h>>
      => (<<I2(mi,ma)!Respond>>_(I2(mi,ma)!vars) <=> <<RespondH(mi,ma,h)>>_<<I2(mi,ma)!vars, h>>)
  BY DEF NextH, InputNumH, RespondH, I2!InputNum, I2!Respond, I2!vars
<1>2. I2(mi,ma)!En <=> turn = "output"  BY ExpandENABLED DEF I2!En, I2!Respond, I2!vars
<1>3. (ENABLED <<RespondH(mi,ma,h)>>_<<I2(mi,ma)!vars, h>>) <=> turn = "output"
  BY ExpandENABLED DEF RespondH, I2!Respond, I2!vars
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF I2!Fair, I2!En
=============================================================================
