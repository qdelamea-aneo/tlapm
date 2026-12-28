------------------------------ MODULE VraiFaux ------------------------------
(* Les huit formules du chapitre 2.  Une formule est << vraie >> si tout      *)
(* comportement la satisfait.  Pour une formule fausse, le theorem prouve     *)
(* qu'elle est fausse sur le comportement indique dans le texte.              *)
EXTENDS Integers, TLAPS
VARIABLE y

(* 1. FAUSSE : \E c : [](y = c).  Comportement : y vaut 0, puis 1.            *)
THEOREM F1 == y = 0 /\ <>(y = 1) => ~\E c : [](y = c)
<1>1. ASSUME NEW CONSTANT c PROVE y = 0 /\ <>(y = 1) => ~[](y = c)
  <2>1. CASE c = 0
    <3>1. ~(y = 1 /\ y = c)  BY <2>1
    <3>. QED  BY <3>1, PTL
  <2>2. CASE c # 0
    <3>1. ~(y = 0 /\ y = c)  BY <2>2
    <3>. QED  BY <3>1, PTL
  <2>. QED  BY <2>1, <2>2
<1>. QED  BY <1>1

(* 2. VRAIE. *)
THEOREM V2 == \EE x : [](y = x)
<1>1. y = y  OBVIOUS
<1>2. [](y = y)  BY <1>1, PTL
<1>. QED  BY <1>2, EEIntro

(* 3. FAUSSE : \EE x : [](x \in Nat /\ x < y).  Comportement : y vaut 0.      *)
THEOREM F3 == [](y = 0) => ~\EE x : [](x \in Nat /\ x < y)
<1>1. ASSUME NEW VARIABLE x PROVE [](x \in Nat /\ x < y) => ~[](y = 0)
  <2>1. ~(x \in Nat /\ x < y /\ y = 0)  OBVIOUS
  <2>. QED  BY <2>1, PTL
<1>2. (\EE x : [](x \in Nat /\ x < y)) => ~[](y = 0)  BY <1>1, EEElim
<1>. QED  BY <1>2, PTL

(* 4. VRAIE : le premier changement de x peut toujours etre insere avant le   *)
(* premier changement de y.                                                   *)
S == INSTANCE AuxStuttering WITH InitCount <- LAMBDA u : 1, Count <- LAMBDA u, w : 0
THEOREM V4 == \EE x : x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x, y>>
<1>1. \EE s : S!After(y, s)
  <2>1. S!Countable(y) => \EE s : S!After(y, s)  BY S!AfterExists, AAElim
  <2>2. S!CountableInit(y) /\ S!CountableNext(y)  BY DEF S!CountableInit, S!CountableNext
  <2>. QED  BY <2>1, <2>2, PTL DEF S!Countable
<1>2. ASSUME NEW VARIABLE s
      PROVE  S!After(y, s) => \EE x : x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x, y>>
  <2>1. S!AfterInit(y, s) => s \in {0, 1} /\ 1 - s = 0  BY DEF S!AfterInit
  <2>2. s \in {0, 1} /\ [S!AfterNext(y, s)]_<<s, y>>
          => /\ (s \in {0, 1})'
             /\ [1 - s = 0 => (1 - s)' = 1 /\ y' = y]_<<1 - s, y>>
    BY DEF S!AfterNext
  <2>3. S!After(y, s) => 1 - s = 0 /\ [][1 - s = 0 => (1 - s)' = 1 /\ y' = y]_<<1 - s, y>>
    BY <2>1, <2>2, PTL DEF S!After
  <2>. QED  BY <2>3, EEIntro
<1>. QED  BY <1>1, <1>2, EEElim

(* 5. VRAIE : x vaut toujours la prochaine valeur de y.                       *)
K == INSTANCE AuxKernel
THEOREM V5 == \EE x : [][y' = x]_y
<1>1. \EE c, t : K!Trace(y, c, t)  BY K!TraceExists, AAElim
<1>2. ASSUME NEW VARIABLE c, NEW VARIABLE t
      PROVE  K!Trace(y, c, t) => \EE x : [][y' = x]_y
  <2>1. [y' # y /\ c' = c + 1 /\ t' = t]_<<c, t, y>> /\ (y = t[c])' => [y' = t[c + 1]]_y
    OBVIOUS
  <2>2. K!Trace(y, c, t) => [][y' = t[c + 1]]_y  BY <2>1, PTL DEF K!Trace
  <2>. QED  BY <2>2, EEIntro
<1>. QED  BY <1>1, <1>2, EEElim

(* 6. FAUSSE dans tout comportement : la premiere partie est vraie, la        *)
(* seconde ne l'est jamais.                                                   *)
THEOREM F6 == /\ (\EE x : [](x = 0)) /\ (\EE x : [](x = 1))
              /\ ~\EE x : [](x = 0) /\ [](x = 1)
<1>1. \EE x : [](x = 0)
  <2>1. 0 = 0  OBVIOUS
  <2>2. [](0 = 0)  BY <2>1, PTL
  <2>. QED  BY <2>2, EEIntro
<1>2. \EE x : [](x = 1)
  <2>1. 1 = 1  OBVIOUS
  <2>2. [](1 = 1)  BY <2>1, PTL
  <2>. QED  BY <2>2, EEIntro
<1>3. ASSUME NEW VARIABLE x PROVE ~([](x = 0) /\ [](x = 1))
  <2>1. ~(x = 0 /\ x = 1)  OBVIOUS
  <2>. QED  BY <2>1, PTL
<1>4. ~\EE x : [](x = 0) /\ [](x = 1)  BY <1>3, EEElim
<1>. QED  BY <1>1, <1>2, <1>4, PTL

(* 7. VRAIE. *)
THEOREM V7 == \AA x : \EE z : [](z # x)
<1>1. ASSUME NEW VARIABLE x PROVE \EE z : [](z # x)
  <2>1. (IF x = 0 THEN 1 ELSE 0) # x  OBVIOUS
  <2>2. []((IF x = 0 THEN 1 ELSE 0) # x)  BY <2>1, PTL
  <2>. QED  BY <2>2, EEIntro
<1>. QED  BY <1>1, AAIntro

(* 8. FAUSSE dans tout comportement. *)
THEOREM F8 == ~\EE z : \AA x : [](z # x)
<1>1. ASSUME NEW VARIABLE z PROVE ~\AA x : [](z # x)
  <2>1. (\AA x : [](z # x)) => [](z # z)  BY AAElim
  <2>2. ~(z # z)  OBVIOUS
  <2>. QED  BY <2>1, <2>2, PTL
<1>. QED  BY <1>1, EEElim
=============================================================================
