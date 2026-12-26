----------------------------- MODULE NegMinMax -----------------------------
(* FALSE statements about modules MinMaxRefine and MinMaxProps.  Every      *)
(* theorem must FAIL, at the step marked FAILS.                             *)
EXTENDS MinMaxProps

(* M1. The mapping y <- {mi, ma} without history: an input strictly between *)
(* mi and ma is added to y but to neither mi nor ma.                        *)
setbar(mi,ma) == {mi, ma} \cap Int
THEOREM M1 == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE y,
                     y = setbar(mi,ma), (y = setbar(mi,ma))', x \in Int
              PROVE  I2(mi,ma)!Respond => I1(y)!Respond
  BY Infs, InfEq DEF setbar, I1!Respond, I2!Respond, I2!IsLeq, I2!IsGeq   (* FAILS *)

(* M2. The safety property without the hypothesis that the answers differ:  *)
(* with Both = Hi it is false.                                              *)
THEOREM M2 == HighSpec => []( x \in {Lo, Hi} => [](x # Both) )
<1>1. ASSUME NEW VARIABLE y PROVE Spec1(y) => []( x \in {Lo, Hi} => [](x # Both) )
  BY HighSafe, PTL DEF SafeProp                                           (* FAILS *)
<1>. QED BY <1>1, EEElim DEF HighSpec

(* M3. A property of the hidden variable y, stated about a variable v       *)
(* of the context (the hidden y itself cannot be named outside \EE).        *)
THEOREM M3 == ASSUME NEW VARIABLE v PROVE LowSpec => [](v \subseteq Int)
<1>1. LowSpec => \EE y : Spec1(y)  BY Refines DEF LowSpec
<1>2. ASSUME NEW VARIABLE y PROVE Spec1(y) => [](v \subseteq Int)
  <2>1. Inv1(y) => v \subseteq Int  BY DEF Inv1                           (* FAILS *)
  <2>. QED BY <2>1, Inv1Ok, PTL
<1>. QED BY <1>1, <1>2, EEElim

(* M4. "Hiding" on the wrong side: the visible part does not determine the  *)
(* hidden variables.                                                        *)
THEOREM M4 == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE m1, NEW VARIABLE m2
              PROVE  LowSpec /\ Spec2(mi,ma) => Spec2(m1,m2)
<1>1. ASSUME NEW VARIABLE a, NEW VARIABLE b PROVE Spec2(a,b) => Spec2(m1,m2)
  BY PTL                                                                  (* FAILS *)
<1>. QED BY <1>1, EEElim DEF LowSpec

(* M5. The low-level specification says nothing about a variable h of the   *)
(* context: only SOME h satisfies SpecH.                                    *)
THEOREM M5 == ASSUME NEW VARIABLE mi, NEW VARIABLE ma, NEW VARIABLE h
              PROVE  Spec2(mi,ma) => SpecH(mi,ma,h)
BY AddHistory, DropHistory, PTL                                           (* FAILS *)
=============================================================================
