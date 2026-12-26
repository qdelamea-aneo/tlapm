-------------------------- MODULE NotMachineClosed --------------------------
(***************************************************************************)
(* Pairs (S, L) that are NOT machine closed, with PROOFS of that fact.     *)
(*                                                                         *)
(* For a state predicate D ("doomed": no behavior of S /\ L passes through *)
(* a state satisfying D) we prove                                          *)
(*        S(x) /\ <>D(x) => ~CL(x)                                         *)
(* where CL(x) == \AA b : Cut(b) => \EE y : S(y) /\ L(y) /\ [](b => y = x) *)
(* is the closure of S /\ L: a behavior of S that reaches a doomed state   *)
(* has a finite prefix that no behavior of S /\ L extends.  The cut is     *)
(* provided by the theorem of module CutPoint.                             *)
(***************************************************************************)
EXTENDS Integers, TLAPS
VARIABLE x

Cut(b)   == /\ b = TRUE
            /\ [][b = TRUE /\ b' = FALSE]_b
            /\ <>(b = FALSE)

(* the counter *)
S(z) == z = 0 /\ [][z' = z+1]_z

LEMMA Typing == ASSUME NEW VARIABLE y PROVE S(y) => [](y \in Nat)
<1>1. y = 0 => y \in Nat  OBVIOUS
<1>2. y \in Nat /\ [y' = y+1]_y => (y \in Nat)'  OBVIOUS
<1>. QED BY <1>1, <1>2, PTL DEF S

-----------------------------------------------------------------------------
(* 1. L1 contradicts S: the counter never equals -1.  Every state is       *)
(*    doomed, so that NO behavior of S satisfies the closure.              *)
L1(z)  == <>(z = -1)
CL1(z) == \AA b : Cut(b) => \EE y : S(y) /\ L1(y) /\ [](b => y = z)
D1(u)  == TRUE
P1 == INSTANCE CutPoint WITH D <- D1

LEMMA Doom1 == ASSUME NEW VARIABLE y PROVE S(y) => ~L1(y)
<1>1. y \in Nat => ~(y = -1)  OBVIOUS
<1>. QED BY <1>1, Typing, PTL DEF L1

THEOREM NotMC1 == S(x) => ~CL1(x)
<1>1. ASSUME S(x), CL1(x) PROVE FALSE
  <2>1. \AA z : <>D1(z) => \EE b : P1!Cut(b) /\ <>(b /\ D1(z))
    BY P1!CutAtAA
  <2>2. <>D1(x) => \EE b : P1!Cut(b) /\ <>(b /\ D1(x))
    BY <2>1, AAElim
  <2>3. \EE b : P1!Cut(b) /\ <>(b /\ D1(x))
    BY <2>2, PTL DEF D1
  <2>4. ASSUME NEW VARIABLE b, P1!Cut(b) /\ <>(b /\ D1(x)) PROVE FALSE
    <3>1. Cut(b) => \EE y : S(y) /\ L1(y) /\ [](b => y = x)
      BY <1>1, AAElim DEF CL1
    <3>2. ASSUME NEW VARIABLE y, S(y) /\ L1(y) /\ [](b => y = x) PROVE FALSE
      BY <3>2, Doom1, PTL
    <3>3. (\EE y : S(y) /\ L1(y) /\ [](b => y = x)) => FALSE
      BY <3>2, EEElim
    <3>. QED BY <2>4, <3>1, <3>3, PTL DEF Cut, P1!Cut
  <2>. QED BY <2>3, <2>4, EEElim
<1>. QED BY <1>1, PTL

-----------------------------------------------------------------------------
(* 2. L2 == []<>(x = 0) is satisfiable together with S (x = 0 forever),    *)
(*    but a behavior that has left 0 cannot come back.                     *)
L2(z)  == []<>(z = 0)
CL2(z) == \AA b : Cut(b) => \EE y : S(y) /\ L2(y) /\ [](b => y = z)
D2(u)  == u # 0
P2 == INSTANCE CutPoint WITH D <- D2

LEMMA Doom2 ==
  ASSUME NEW VARIABLE b, NEW VARIABLE y
  PROVE  S(y) /\ [](b => y = x) /\ <>(b /\ D2(x)) => ~L2(y)
<1>1. y \in Nat /\ D2(y) /\ [y' = y+1]_y => D2(y)'  BY DEF D2
<1>2. D2(y) => ~(y = 0)  BY DEF D2
<1>3. b /\ D2(x) /\ (b => y = x) => D2(y)  OBVIOUS
<1>. QED BY <1>1, <1>2, <1>3, Typing, PTL DEF S, L2

THEOREM NotMC2 == S(x) /\ <>(x # 0) => ~CL2(x)
<1>1. ASSUME S(x), <>(x # 0), CL2(x) PROVE FALSE
  <2>1. \AA z : <>D2(z) => \EE b : P2!Cut(b) /\ <>(b /\ D2(z))
    BY P2!CutAtAA
  <2>2. <>D2(x) => \EE b : P2!Cut(b) /\ <>(b /\ D2(x))
    BY <2>1, AAElim
  <2>3. \EE b : P2!Cut(b) /\ <>(b /\ D2(x))
    BY <1>1, <2>2, PTL DEF D2
  <2>4. ASSUME NEW VARIABLE b, P2!Cut(b) /\ <>(b /\ D2(x)) PROVE FALSE
    <3>1. Cut(b) => \EE y : S(y) /\ L2(y) /\ [](b => y = x)
      BY <1>1, AAElim DEF CL2
    <3>2. ASSUME NEW VARIABLE y, S(y) /\ L2(y) /\ [](b => y = x) PROVE FALSE
      BY <2>4, <3>2, Doom2, PTL
    <3>3. (\EE y : S(y) /\ L2(y) /\ [](b => y = x)) => FALSE
      BY <3>2, EEElim
    <3>. QED BY <2>4, <3>1, <3>3, PTL DEF Cut, P2!Cut
  <2>. QED BY <2>3, <2>4, EEElim
<1>. QED BY <1>1, PTL

-----------------------------------------------------------------------------
(* 3. Specifying Systems (8.40): weak fairness of an action that is not a  *)
(*    subaction of the next-state action.  Once x > 99 the action          *)
(*    x' = x - 1 is enabled forever and S never allows it.                 *)
Down(z) == z > 99 /\ z' = z - 1
L3(z)   == WF_z(Down(z))
CL3(z)  == \AA b : Cut(b) => \EE y : S(y) /\ L3(y) /\ [](b => y = z)
D3(u)   == u > 99
P3 == INSTANCE CutPoint WITH D <- D3

LEMMA Doom3 ==
  ASSUME NEW VARIABLE b, NEW VARIABLE y
  PROVE  S(y) /\ [](b => y = x) /\ <>(b /\ D3(x)) => ~L3(y)
<1>1. y \in Nat /\ D3(y) /\ [y' = y+1]_y => D3(y)'  BY DEF D3
<1>2. y \in Nat /\ D3(y) => ENABLED <<Down(y)>>_y
  BY ExpandENABLED DEF D3, Down
<1>3. y \in Nat /\ [y' = y+1]_y => ~<<Down(y)>>_y  BY DEF Down
<1>4. b /\ D3(x) /\ (b => y = x) => D3(y)  OBVIOUS
<1>. QED BY <1>1, <1>2, <1>3, <1>4, Typing, PTL DEF S, L3

THEOREM NotMC3 == S(x) /\ <>(x > 99) => ~CL3(x)
<1>1. ASSUME S(x), <>(x > 99), CL3(x) PROVE FALSE
  <2>1. \AA z : <>D3(z) => \EE b : P3!Cut(b) /\ <>(b /\ D3(z))
    BY P3!CutAtAA
  <2>2. <>D3(x) => \EE b : P3!Cut(b) /\ <>(b /\ D3(x))
    BY <2>1, AAElim
  <2>3. \EE b : P3!Cut(b) /\ <>(b /\ D3(x))
    BY <1>1, <2>2, PTL DEF D3
  <2>4. ASSUME NEW VARIABLE b, P3!Cut(b) /\ <>(b /\ D3(x)) PROVE FALSE
    <3>1. Cut(b) => \EE y : S(y) /\ L3(y) /\ [](b => y = x)
      BY <1>1, AAElim DEF CL3
    <3>2. ASSUME NEW VARIABLE y, S(y) /\ L3(y) /\ [](b => y = x) PROVE FALSE
      BY <2>4, <3>2, Doom3, PTL
    <3>3. (\EE y : S(y) /\ L3(y) /\ [](b => y = x)) => FALSE
      BY <3>2, EEElim
    <3>. QED BY <2>4, <3>1, <3>3, PTL DEF Cut, P3!Cut
  <2>. QED BY <2>3, <2>4, EEElim
<1>. QED BY <1>1, PTL

-----------------------------------------------------------------------------
(* 4. Lamport's example (TLA+ group, 2020):                                *)
(*      S4 == x \in {1,2} /\ [][x' = x + x]_x      L4 == <>(x = 17)        *)
S4(z)  == z \in {1,2} /\ [][z' = z + z]_z
L4(z)  == <>(z = 17)
CL4(z) == \AA b : Cut(b) => \EE y : S4(y) /\ L4(y) /\ [](b => y = z)
D4(u)  == TRUE
P4 == INSTANCE CutPoint WITH D <- D4
Inv4(u) == u \in {1, 2, 4, 8, 16} \/ (u \in Nat /\ u >= 32)

LEMMA Doom4 == ASSUME NEW VARIABLE y PROVE S4(y) => ~L4(y)
<1>1. y \in {1,2} => Inv4(y)  BY DEF Inv4
<1>2. Inv4(y) /\ [y' = y + y]_y => Inv4(y)'  BY DEF Inv4
<1>3. Inv4(y) => ~(y = 17)  BY DEF Inv4
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF S4, L4

THEOREM NotMC4 == S4(x) => ~CL4(x)
<1>1. ASSUME S4(x), CL4(x) PROVE FALSE
  <2>1. \AA z : <>D4(z) => \EE b : P4!Cut(b) /\ <>(b /\ D4(z))
    BY P4!CutAtAA
  <2>2. <>D4(x) => \EE b : P4!Cut(b) /\ <>(b /\ D4(x))
    BY <2>1, AAElim
  <2>3. \EE b : P4!Cut(b) /\ <>(b /\ D4(x))
    BY <2>2, PTL DEF D4
  <2>4. ASSUME NEW VARIABLE b, P4!Cut(b) /\ <>(b /\ D4(x)) PROVE FALSE
    <3>1. Cut(b) => \EE y : S4(y) /\ L4(y) /\ [](b => y = x)
      BY <1>1, AAElim DEF CL4
    <3>2. ASSUME NEW VARIABLE y, S4(y) /\ L4(y) /\ [](b => y = x) PROVE FALSE
      BY <3>2, Doom4, PTL
    <3>3. (\EE y : S4(y) /\ L4(y) /\ [](b => y = x)) => FALSE
      BY <3>2, EEElim
    <3>. QED BY <2>4, <3>1, <3>3, PTL DEF Cut, P4!Cut
  <2>. QED BY <2>3, <2>4, EEElim
<1>. QED BY <1>1, PTL

-----------------------------------------------------------------------------
(* 5. A liveness property that requires an action which the safety part    *)
(*    may disable for ever: from 0 the system may go to 1 and come back,   *)
(*    or go to the dead end 2; L5 requires infinitely many returns.        *)
Go(z)   == z = 0 /\ z' \in {1, 2}
Back(z) == z = 1 /\ z' = 0
S5(z)   == z = 0 /\ [][Go(z) \/ Back(z)]_z
L5(z)   == []<><<Back(z)>>_z
CL5(z)  == \AA b : Cut(b) => \EE y : S5(y) /\ L5(y) /\ [](b => y = z)
D5(u)   == u = 2
P5 == INSTANCE CutPoint WITH D <- D5

LEMMA Doom5 ==
  ASSUME NEW VARIABLE b, NEW VARIABLE y
  PROVE  S5(y) /\ [](b => y = x) /\ <>(b /\ D5(x)) => ~L5(y)
<1>1. D5(y) /\ [Go(y) \/ Back(y)]_y => D5(y)' /\ ~<<Back(y)>>_y
  BY DEF D5, Go, Back
<1>2. b /\ D5(x) /\ (b => y = x) => D5(y)  OBVIOUS
<1>. QED BY <1>1, <1>2, PTL DEF S5, L5

THEOREM NotMC5 == S5(x) /\ <>(x = 2) => ~CL5(x)
<1>1. ASSUME S5(x), <>(x = 2), CL5(x) PROVE FALSE
  <2>1. \AA z : <>D5(z) => \EE b : P5!Cut(b) /\ <>(b /\ D5(z))
    BY P5!CutAtAA
  <2>2. <>D5(x) => \EE b : P5!Cut(b) /\ <>(b /\ D5(x))
    BY <2>1, AAElim
  <2>3. \EE b : P5!Cut(b) /\ <>(b /\ D5(x))
    BY <1>1, <2>2, PTL DEF D5
  <2>4. ASSUME NEW VARIABLE b, P5!Cut(b) /\ <>(b /\ D5(x)) PROVE FALSE
    <3>1. Cut(b) => \EE y : S5(y) /\ L5(y) /\ [](b => y = x)
      BY <1>1, AAElim DEF CL5
    <3>2. ASSUME NEW VARIABLE y, S5(y) /\ L5(y) /\ [](b => y = x) PROVE FALSE
      BY <2>4, <3>2, Doom5, PTL
    <3>3. (\EE y : S5(y) /\ L5(y) /\ [](b => y = x)) => FALSE
      BY <3>2, EEElim
    <3>. QED BY <2>4, <3>1, <3>3, PTL DEF Cut, P5!Cut
  <2>. QED BY <2>3, <2>4, EEElim
<1>. QED BY <1>1, PTL
=============================================================================
