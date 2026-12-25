------------------------------ MODULE ToggleSF ------------------------------
(***************************************************************************)
(* Third use of the generic theorem of module FairMC, with STRONG          *)
(* fairness.  A switch s is flipped at will; the action Fire increments    *)
(* the counter c and is enabled only when the switch is on.                *)
(*     S == s = 0 /\ c = 0 /\ [][Flip \/ Fire]_<<s, c>>                    *)
(*     L == SF_<<s, c>>(Fire)                                              *)
(* Flip disables Fire, so that L is stronger than weak fairness: the       *)
(* behavior that flips for ever and never fires satisfies WF(Fire) and     *)
(* violates L.  The pair (S, L) is machine closed.                         *)
(***************************************************************************)
EXTENDS Naturals, TLAPS
VARIABLES s, c

Init(m,n) == m = 0 /\ n = 0
Flip(m,n) == m' = 1 - m /\ n' = n
Fire(m,n) == m = 1 /\ n' = n + 1 /\ m' = m
Next(m,n) == Flip(m,n) \/ Fire(m,n)

S(m,n) == Init(m,n) /\ [][Next(m,n)]_<<m,n>>
L(m,n) == SF_<<m,n>>(Fire(m,n))

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)
CL(m,n)  == \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                            /\ [](b => y1 = m /\ y2 = n)

-----------------------------------------------------------------------------
(* the specification as relations on pairs *)
GInit(u)   == u = <<0, 0>>
GFlip(u,w) == w = <<1 - u[1], u[2]>>
GFire(u,w) == u[1] = 1 /\ w = <<u[1], u[2] + 1>>
GNext(u,w) == GFlip(u,w) \/ GFire(u,w)
G == INSTANCE FairMC WITH Init <- GInit, Next <- GNext, A <- GFire

LEMMA Sub == \A u, w : GFire(u,w) => GNext(u,w)
BY DEF GNext

LEMMA ToGeneric ==
  ASSUME NEW VARIABLE x
  PROVE  S(s,c) /\ [](x = <<s,c>>) => G!S(x)
<1>1. Init(s,c) /\ x = <<s,c>> => GInit(x)
  BY DEF Init, GInit
<1>2. [Next(s,c)]_<<s,c>> /\ x = <<s,c>> /\ (x = <<s,c>>)' => [GNext(x, x')]_x
  BY DEF Next, Flip, Fire, GNext, GFlip, GFire
<1>. QED BY <1>1, <1>2, PTL DEF S, G!S

Pairs == {0, 1} \X Nat

LEMMA FromGeneric ==
  ASSUME NEW VARIABLE b, NEW VARIABLE x, NEW VARIABLE g,
         NEW VARIABLE y1, NEW VARIABLE y2
  PROVE  /\ [](x = <<s,c>>)
         /\ G!S(g) /\ G!LS(g) /\ [](b => g = x)
         /\ [](y1 = g[1]) /\ [](y2 = g[2])
         => S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = s /\ y2 = c)
<1>1. GInit(g) => g \in Pairs
  BY DEF GInit, Pairs
<1>2. g \in Pairs /\ [GNext(g, g')]_g => (g \in Pairs)'
  BY DEF GNext, GFlip, GFire, Pairs
<1>3. GInit(g) /\ y1 = g[1] /\ y2 = g[2] => Init(y1,y2)
  BY DEF GInit, Init
<1>4. /\ g \in Pairs /\ [GNext(g, g')]_g
      /\ y1 = g[1] /\ y2 = g[2] /\ (y1 = g[1])' /\ (y2 = g[2])'
      => [Next(y1,y2)]_<<y1,y2>>
  BY DEF GNext, GFlip, GFire, Pairs, Next, Flip, Fire
<1>5. /\ g \in Pairs /\ <<G!Act(g)>>_g
      /\ y1 = g[1] /\ y2 = g[2] /\ (y1 = g[1])' /\ (y2 = g[2])'
      => <<Fire(y1,y2)>>_<<y1,y2>>
  BY DEF G!Act, GFire, Pairs, Fire
<1>6. /\ g \in Pairs /\ y1 = g[1] /\ y2 = g[2]
      /\ ENABLED <<Fire(y1,y2)>>_<<y1,y2>>
      => G!En(g)
  <2>1. (ENABLED <<Fire(y1,y2)>>_<<y1,y2>>) => y1 = 1
    BY ExpandENABLED DEF Fire
  <2>2. ASSUME g \in Pairs, g[1] = 1 PROVE G!En(g)
    <3>1. GFire(g, <<g[1], g[2] + 1>>) /\ <<g[1], g[2] + 1>> # g
      BY <2>2 DEF GFire, Pairs
    <3>. QED BY <3>1 DEF G!En
  <2>. QED BY <2>1, <2>2
<1>7. /\ (b => g = x) /\ x = <<s,c>> /\ y1 = g[1] /\ y2 = g[2]
      => (b => y1 = s /\ y2 = c)
  OBVIOUS
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, PTL DEF S, L, G!S, G!LS

THEOREM MachineClosed == S(s,c) => CL(s,c)
<1>1. ASSUME S(s,c)
      PROVE  \AA b : Cut(b) => \EE y1, y2 : S(y1,y2) /\ L(y1,y2)
                                            /\ [](b => y1 = s /\ y2 = c)
  <2>1. ASSUME NEW VARIABLE b, Cut(b)
        PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = s /\ y2 = c)
    (* a variable x for the pair <<s, c>> *)
    <3>1. \EE x : [](x = <<s,c>>)
      <4>1. ASSUME NEW VARIABLE x, [](x = <<s,c>>) PROVE [](x = <<s,c>>)
        BY <4>1
      <4>. QED BY <4>1, EEIntro
    <3>2. ASSUME NEW VARIABLE x, [](x = <<s,c>>)
          PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = s /\ y2 = c)
      (* the generic theorem for x *)
      <4>1. \AA z : G!S(z) <=> G!CL(z)
        BY Sub, G!MachineClosureAA, PTL
      <4>2. G!S(x) <=> G!CL(x)
        BY <4>1, AAElim
      <4>3. G!CL(x)
        BY <1>1, <3>2, <4>2, ToGeneric, PTL
      <4>4. G!Cut(b) => \EE y : G!S(y) /\ G!LW(y) /\ G!LS(y) /\ [](b => y = x)
        BY <4>3, AAElim DEF G!CL
      (* the two components of its witness g *)
      <4>5. ASSUME NEW VARIABLE g,
                   G!S(g) /\ G!LW(g) /\ G!LS(g) /\ [](b => g = x)
            PROVE  \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = s /\ y2 = c)
        <5>1. ASSUME NEW VARIABLE y1, NEW VARIABLE y2,
                     [](y1 = g[1]), [](y2 = g[2])
              PROVE  S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = s /\ y2 = c)
          BY <3>2, <4>5, <5>1, FromGeneric, PTL
        <5>. QED BY <5>1, EEIntro
      <4>6. (\EE y : G!S(y) /\ G!LW(y) /\ G!LS(y) /\ [](b => y = x))
              => \EE y1, y2 : S(y1,y2) /\ L(y1,y2) /\ [](b => y1 = s /\ y2 = c)
        BY <4>5, EEElim
      <4>. QED BY <2>1, <4>4, <4>6, PTL DEF Cut, G!Cut
    <3>. QED BY <3>1, <3>2, EEElim
  <2>. QED BY <2>1, AAIntro
<1>. QED BY <1>1, PTL DEF CL
=============================================================================
