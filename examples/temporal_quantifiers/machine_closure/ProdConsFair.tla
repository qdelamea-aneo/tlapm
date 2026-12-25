---------------------------- MODULE ProdConsFair ----------------------------
(***************************************************************************)
(* Second use of the generic theorem of module FairMC: the producer and    *)
(* consumer of module ProdConsMC (two variables, two actions), with WEAK   *)
(* and with STRONG fairness of the consumer.                               *)
(*                                                                         *)
(* FairMC speaks about ONE variable.  It is instantiated for a variable    *)
(* whose values are the pairs <<p, q>>; the proof below moves between the  *)
(* pair-valued variable and the two variables with EEIntro (witnesses      *)
(* <<p, q>>, g[1] and g[2]).  What remains for the user is first-order:    *)
(* lemma Sub, the action steps of ToGeneric and FromGeneric, and one       *)
(* ENABLED computation.                                                    *)
(***************************************************************************)
EXTENDS Naturals, TLAPS
VARIABLES p, q

Init(m,n) == m = 0 /\ n = 0
Put(m,n)  == m = n /\ m' = m + 1 /\ n' = n
Get(m,n)  == m # n /\ n' = n + 1 /\ m' = m
Next(m,n) == Put(m,n) \/ Get(m,n)

S(m,n)  == Init(m,n) /\ [][Next(m,n)]_<<m,n>>
LW(m,n) == WF_<<m,n>>(Get(m,n))
LS(m,n) == SF_<<m,n>>(Get(m,n))

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
(* closure of S /\ LW, and of S /\ LS *)
CLW(m,n) == \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ LW(y1,y2)
                                            /\ [](b => y1 = m /\ y2 = n)
CLS(m,n) == \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ LS(y1,y2)
                                            /\ [](b => y1 = m /\ y2 = n)

-----------------------------------------------------------------------------
(* the specification as relations on pairs *)
GInit(u)   == u = <<0, 0>>
GPut(u,w)  == u[1] = u[2] /\ w = <<u[1] + 1, u[2]>>
GGet(u,w)  == u[1] # u[2] /\ w = <<u[1], u[2] + 1>>
GNext(u,w) == GPut(u,w) \/ GGet(u,w)
G == INSTANCE FairMC WITH Init <- GInit, Next <- GNext, A <- GGet

LEMMA Sub == \A u, w : GGet(u,w) => GNext(u,w)
BY DEF GNext

LEMMA ToGeneric ==
  ASSUME NEW VARIABLE x
  PROVE  S(p,q) /\ [](x = <<p,q>>) => G!S(x)
<1>1. Init(p,q) /\ x = <<p,q>> => GInit(x)
  BY DEF Init, GInit
<1>2. [Next(p,q)]_<<p,q>> /\ x = <<p,q>> /\ (x = <<p,q>>)' => [GNext(x, x')]_x
  BY DEF Next, Put, Get, GNext, GPut, GGet
<1>. QED BY <1>1, <1>2, PTL DEF S, G!S

Pairs == Nat \X Nat

LEMMA FromGeneric ==
  ASSUME NEW VARIABLE b, NEW VARIABLE x, NEW VARIABLE g,
         NEW VARIABLE y1, NEW VARIABLE y2
  PROVE  /\ [](x = <<p,q>>)
         /\ G!S(g) /\ G!LW(g) /\ G!LS(g) /\ [](b => g = x)
         /\ [](y1 = g[1]) /\ [](y2 = g[2])
         => /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
            /\ [](b => y1 = p /\ y2 = q)
<1>1. GInit(g) => g \in Pairs
  BY DEF GInit, Pairs
<1>2. g \in Pairs /\ [GNext(g, g')]_g => (g \in Pairs)'
  BY DEF GNext, GPut, GGet, Pairs
<1>3. GInit(g) /\ y1 = g[1] /\ y2 = g[2] => Init(y1,y2)
  BY DEF GInit, Init
<1>4. /\ g \in Pairs /\ [GNext(g, g')]_g
      /\ y1 = g[1] /\ y2 = g[2] /\ (y1 = g[1])' /\ (y2 = g[2])'
      => [Next(y1,y2)]_<<y1,y2>>
  BY DEF GNext, GPut, GGet, Pairs, Next, Put, Get
<1>5. /\ g \in Pairs /\ <<G!Act(g)>>_g
      /\ y1 = g[1] /\ y2 = g[2] /\ (y1 = g[1])' /\ (y2 = g[2])'
      => <<Get(y1,y2)>>_<<y1,y2>>
  BY DEF G!Act, GGet, Pairs, Get
<1>6. /\ g \in Pairs /\ y1 = g[1] /\ y2 = g[2]
      /\ ENABLED <<Get(y1,y2)>>_<<y1,y2>>
      => G!En(g)
  <2>1. (ENABLED <<Get(y1,y2)>>_<<y1,y2>>) => y1 # y2
    BY ExpandENABLED DEF Get
  <2>2. ASSUME g \in Pairs, g[1] # g[2] PROVE G!En(g)
    <3>1. GGet(g, <<g[1], g[2] + 1>>) /\ <<g[1], g[2] + 1>> # g
      BY <2>2 DEF GGet, Pairs
    <3>. QED BY <3>1 DEF G!En
  <2>. QED BY <2>1, <2>2
<1>7. /\ (b => g = x) /\ x = <<p,q>> /\ y1 = g[1] /\ y2 = g[2]
      => (b => y1 = p /\ y2 = q)
  OBVIOUS
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, PTL
     DEF S, LW, LS, G!S, G!LW, G!LS

(* (S, WF(Get) /\ SF(Get)) is machine closed *)
LEMMA Both ==
  ASSUME S(p,q), NEW VARIABLE b, Cut(b)
  PROVE  \EE y1, y2 : /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                      /\ [](b => y1 = p /\ y2 = q)
<1>1. \EE x : [](x = <<p,q>>)
  <2>1. ASSUME NEW VARIABLE x, [](x = <<p,q>>) PROVE [](x = <<p,q>>)
    BY <2>1
  <2>. QED BY <2>1, EEIntro
<1>2. ASSUME NEW VARIABLE x, [](x = <<p,q>>)
      PROVE  \EE y1, y2 : /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                          /\ [](b => y1 = p /\ y2 = q)
  <2>1. \AA z : G!S(z) <=> G!CL(z)
    BY Sub, G!MachineClosureAA, PTL
  <2>2. G!S(x) <=> G!CL(x)
    BY <2>1, AAElim
  <2>3. G!CL(x)
    BY <1>2, <2>2, ToGeneric, PTL
  <2>4. G!Cut(b) => \EE y : G!S(y) /\ G!LW(y) /\ G!LS(y) /\ [](b => y = x)
    BY <2>3, AAElim DEF G!CL
  <2>5. ASSUME NEW VARIABLE g,
               G!S(g) /\ G!LW(g) /\ G!LS(g) /\ [](b => g = x)
        PROVE  \EE y1, y2 : /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                            /\ [](b => y1 = p /\ y2 = q)
    <3>1. ASSUME NEW VARIABLE y1, NEW VARIABLE y2,
                 [](y1 = g[1]), [](y2 = g[2])
          PROVE  /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                 /\ [](b => y1 = p /\ y2 = q)
      BY <1>2, <2>5, <3>1, FromGeneric, PTL
    <3>. QED BY <3>1, EEIntro
  <2>6. (\EE y : G!S(y) /\ G!LW(y) /\ G!LS(y) /\ [](b => y = x))
          => \EE y1, y2 : /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                          /\ [](b => y1 = p /\ y2 = q)
    BY <2>5, EEElim
  <2>. QED BY <2>4, <2>6, PTL DEF Cut, G!Cut
<1>. QED BY <1>1, <1>2, EEElim

THEOREM MachineClosedWF == S(p,q) => CLW(p,q)
<1>1. ASSUME S(p,q)
      PROVE  \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ LW(y1,y2)
                                            /\ [](b => y1 = p /\ y2 = q)
  <2>1. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y1, y2 : S(y1,y2) /\ LW(y1,y2) /\ [](b => y1 = p /\ y2 = q)
    <3>1. \EE y1, y2 : /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                       /\ [](b => y1 = p /\ y2 = q)
      BY <1>1, <2>1, Both, PTL
    <3>2. ASSUME NEW VARIABLE g1, NEW VARIABLE g2,
                 /\ S(g1,g2) /\ LW(g1,g2) /\ LS(g1,g2)
                 /\ [](b => g1 = p /\ g2 = q)
          PROVE  \EE y1, y2 : S(y1,y2) /\ LW(y1,y2) /\ [](b => y1 = p /\ y2 = q)
      BY <3>2, EEIntro
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CLW

THEOREM MachineClosedSF == S(p,q) => CLS(p,q)
<1>1. ASSUME S(p,q)
      PROVE  \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ LS(y1,y2)
                                            /\ [](b => y1 = p /\ y2 = q)
  <2>1. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y1, y2 : S(y1,y2) /\ LS(y1,y2) /\ [](b => y1 = p /\ y2 = q)
    <3>1. \EE y1, y2 : /\ S(y1,y2) /\ LW(y1,y2) /\ LS(y1,y2)
                       /\ [](b => y1 = p /\ y2 = q)
      BY <1>1, <2>1, Both, PTL
    <3>2. ASSUME NEW VARIABLE g1, NEW VARIABLE g2,
                 /\ S(g1,g2) /\ LW(g1,g2) /\ LS(g1,g2)
                 /\ [](b => g1 = p /\ g2 = q)
          PROVE  \EE y1, y2 : S(y1,y2) /\ LS(y1,y2) /\ [](b => y1 = p /\ y2 = q)
      BY <3>2, EEIntro
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CLS
=============================================================================
