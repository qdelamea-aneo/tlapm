----------------------- MODULE ProphecyExample -----------------------
(* A prophecy variable: the specification chooses before the implementation
   does.  See module AuxProphecy. *)
EXTENDS Naturals, TLAPS
CONSTANT None
ASSUME NoneNat == None \notin Nat
VARIABLE x
Impl    == x = None /\ [][IF x = None THEN x' \in Nat
                                      ELSE x' = None]_x
Spec(z) == /\ x = None /\ z \in Nat
           /\ [][IF x = None THEN x' = z /\ z' \in Nat
                             ELSE x' = None /\ z' = z]_<<x, z>>

P == INSTANCE AuxProphecy WITH
       Values <- Nat,
       Uses   <- LAMBDA u, w : u = None,
       Good   <- LAMBDA i, u, w : w = i

THEOREM Impl => \EE z : Spec(z)
<1>1. P!Possible(x) => \EE p : P!Prophecy(x, p)
  BY P!ProphecyExists, AAElim
<1>2. Impl => P!Possible(x)
  <2>1. P!PossibleInit                   BY DEF P!PossibleInit
  <2>2. [IF x = None THEN x' \in Nat ELSE x' = None]_x
          => [P!PossibleNext(x)]_x       BY DEF P!PossibleNext
  <2>. QED  BY <2>1, <2>2, PTL DEF Impl, P!Possible
<1>3. ASSUME NEW VARIABLE p
      PROVE  P!Prophecy(x, p) => (Impl => \EE z : Spec(z))
  <2>1. P!ProphecyInit(p) => p \in Nat   BY DEF P!ProphecyInit
  <2>2. /\ [IF x = None THEN x' \in Nat ELSE x' = None]_x
        /\ [P!ProphecyNext(x, p)]_<<p, x>>
        => [IF x = None THEN x' = p /\ p' \in Nat
                        ELSE x' = None /\ p' = p]_<<x, p>>
    BY DEF P!ProphecyNext
  <2>3. Impl /\ P!Prophecy(x, p) => Spec(p)
    BY <2>1, <2>2, PTL DEF Impl, Spec, P!Prophecy
  <2>. QED  BY <2>3, EEIntro
<1>4. (\EE p : P!Prophecy(x, p)) => (Impl => \EE z : Spec(z))
  BY <1>3, EEElim
<1>. QED  BY <1>1, <1>2, <1>4, PTL
======================================================================
