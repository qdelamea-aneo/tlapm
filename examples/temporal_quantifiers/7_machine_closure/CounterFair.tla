---------------------------- MODULE CounterFair ----------------------------
(***************************************************************************)
(* First use of the generic theorem of module FairMC: the counter          *)
(*     S == x = 0 /\ [][x' = x+1]_x       L == WF_x(x' = x+1)              *)
(* The user proves                                                         *)
(*   - the first-order assumption of FairMC (the fair action is a          *)
(*     subaction: lemma Sub),                                              *)
(*   - that his formulas are the formulas of FairMC (lemmas ToGeneric and  *)
(*     FromGeneric; one ENABLED computation),                              *)
(* and transfers the theorem with AAElim/AAIntro and EEElim/EEIntro.       *)
(***************************************************************************)
EXTENDS Naturals, TLAPS
VARIABLE x

S(z) == z = 0 /\ [][z' = z+1]_z
L(z) == WF_z(z' = z+1)

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(z)    == \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = z)

-----------------------------------------------------------------------------
GInit(u)   == u = 0
GNext(u,w) == w = u + 1
G == INSTANCE FairMC WITH Init <- GInit, Next <- GNext, A <- GNext

LEMMA Sub == \A u, w : GNext(u,w) => GNext(u,w)
OBVIOUS

LEMMA ToGeneric == S(x) => G!S(x)
<1>1. x = 0 => GInit(x)  BY DEF GInit
<1>2. [x' = x+1]_x => [GNext(x, x')]_x  BY DEF GNext
<1>. QED BY <1>1, <1>2, PTL DEF S, G!S

LEMMA FromGeneric ==
  ASSUME NEW VARIABLE g
  PROVE  G!S(g) /\ G!LW(g) => S(g) /\ L(g)
<1>1. GInit(g) => g = 0  BY DEF GInit
<1>2. [GNext(g, g')]_g => [g' = g+1]_g  BY DEF GNext
<1>3. <<G!Act(g)>>_g => <<g' = g+1>>_g  BY DEF G!Act, GNext
<1>4. (ENABLED <<g' = g+1>>_g) => G!En(g)
  BY ExpandENABLED DEF G!En, GNext
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF S, L, G!S, G!LW

THEOREM MachineClosed == S(x) => CL(x)
<1>1. ASSUME S(x)
      PROVE  \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x)
  <2>1. G!CL(x)
    <3>1. \AA z : G!S(z) <=> G!CL(z)
      BY Sub, G!MachineClosureAA, PTL
    <3>2. G!S(x) <=> G!CL(x)
      BY <3>1, AAElim
    <3>. QED BY <1>1, <3>2, ToGeneric, PTL
  <2>2. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y : S(y) /\ L(y) /\ [](b => y = x)
    <3>1. G!Cut(b) => \EE y : G!S(y) /\ G!LW(y) /\ G!LS(y) /\ [](b => y = x)
      BY <2>1, AAElim DEF G!CL
    <3>2. ASSUME NEW VARIABLE g, G!S(g) /\ G!LW(g) /\ G!LS(g) /\ [](b => g = x)
          PROVE  \EE y : S(y) /\ L(y) /\ [](b => y = x)
      <4>1. S(g) /\ L(g) /\ [](b => g = x)
        BY <3>2, FromGeneric, PTL
      <4>. QED BY <4>1, EEIntro
    <3>3. (\EE y : G!S(y) /\ G!LW(y) /\ G!LS(y) /\ [](b => y = x))
            => \EE y : S(y) /\ L(y) /\ [](b => y = x)
      BY <3>2, EEElim
    <3>. QED BY <2>2, <3>1, <3>3, PTL DEF Cut, G!Cut
  <2>. QED BY <2>2, AAIntro
<1>. QED BY <1>1, PTL DEF CL
=============================================================================
