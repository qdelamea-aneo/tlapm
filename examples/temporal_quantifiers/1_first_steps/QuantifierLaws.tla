------------------------ MODULE QuantifierLaws ------------------------
(* The usual laws of quantifiers, for \EE.  They are proof patterns and not
   library theorems: tlapm cannot state a theorem about an arbitrary
   temporal formula F(x), so copy the proof that you need.  F, G and P stand
   for formulas of your specification.

   The scheme is always the same.  Eliminate the \EE on the left with a step
   that names a new variable; introduce the \EE on the right; EEElim ends. *)
EXTENDS Naturals, TLAPS
VARIABLE y

F(x) == x = 0 /\ [][x' = x + 1]_x
G(x) == [](x \in Nat)
K(x, z) == [](x = 0) /\ [][y' = z]_<<y, z>>
P    == [](y = 0)

(* What F and G have to do with each other is proved for every variable. *)
LEMMA FG == ASSUME NEW VARIABLE x PROVE F(x) => G(x)
<1>1. x = 0 => x \in Nat  OBVIOUS
<1>2. x \in Nat /\ [x' = x + 1]_x => (x \in Nat)'  OBVIOUS
<1>. QED  BY <1>1, <1>2, PTL DEF F, G
-----------------------------------------------------------------------
(* If F implies G then \EE x : F implies \EE x : G. *)
THEOREM Monotonicity == (\EE x : F(x)) => \EE x : G(x)
<1>1. ASSUME NEW VARIABLE x PROVE F(x) => \EE z : G(z)
  <2>1. F(x) => G(x)  BY FG, PTL
  <2>. QED  BY <2>1, EEIntro
<1>. QED  BY <1>1, EEElim

(* The order of two quantifiers does not matter, and \EE x, z is \EE x : \EE z.
   The step <2>1 introduces both at once. *)
THEOREM Exchange == (\EE x : \EE z : K(x, z)) => \EE z : \EE x : K(x, z)
<1>1. ASSUME NEW VARIABLE x PROVE (\EE z : K(x, z)) => \EE b : \EE a : K(a, b)
  <2>1. ASSUME NEW VARIABLE z PROVE K(x, z) => \EE b : \EE a : K(a, b)
    <3>1. K(x, z) => \EE a : K(a, z)  BY EEIntro
    <3>. QED  BY <3>1, EEIntro
  <2>. QED  BY <2>1, EEElim
<1>. QED  BY <1>1, EEElim

THEOREM Pairs == (\EE x, z : K(x, z)) <=> \EE x : \EE z : K(x, z)
<1>1. (\EE x, z : K(x, z)) => \EE x : \EE z : K(x, z)
  <2>1. ASSUME NEW VARIABLE x, NEW VARIABLE z
        PROVE  K(x, z) => \EE a : \EE b : K(a, b)
    <3>1. K(x, z) => \EE b : K(x, b)  BY EEIntro
    <3>. QED  BY <3>1, EEIntro
  <2>. QED  BY <2>1, EEElim
<1>2. (\EE x : \EE z : K(x, z)) => \EE x, z : K(x, z)
  <2>1. ASSUME NEW VARIABLE x PROVE (\EE z : K(x, z)) => \EE a, b : K(a, b)
    <3>1. ASSUME NEW VARIABLE z PROVE K(x, z) => \EE a, b : K(a, b)  BY EEIntro
    <3>. QED  BY <3>1, EEElim
  <2>. QED  BY <2>1, EEElim
<1>. QED  BY <1>1, <1>2, PTL

(* \EE distributes over \/. *)
THEOREM Disjunction == (\EE x : F(x) \/ G(x)) <=> (\EE x : F(x)) \/ (\EE x : G(x))
<1>1. (\EE x : F(x) \/ G(x)) => (\EE x : F(x)) \/ (\EE x : G(x))
  <2>1. ASSUME NEW VARIABLE x
        PROVE  F(x) \/ G(x) => (\EE z : F(z)) \/ (\EE z : G(z))
    <3>1. F(x) => \EE z : F(z)  BY EEIntro
    <3>2. G(x) => \EE z : G(z)  BY EEIntro
    <3>. QED  BY <3>1, <3>2, PTL
  <2>. QED  BY <2>1, EEElim
<1>2. (\EE x : F(x)) => \EE x : F(x) \/ G(x)
  <2>1. ASSUME NEW VARIABLE x PROVE F(x) => \EE z : F(z) \/ G(z)
    <3>1. F(x) => F(x) \/ G(x)  OBVIOUS
    <3>. QED  BY <3>1, EEIntro
  <2>. QED  BY <2>1, EEElim
<1>3. (\EE x : G(x)) => \EE x : F(x) \/ G(x)
  <2>1. ASSUME NEW VARIABLE x PROVE G(x) => \EE z : F(z) \/ G(z)
    <3>1. G(x) => F(x) \/ G(x)  OBVIOUS
    <3>. QED  BY <3>1, EEIntro
  <2>. QED  BY <2>1, EEElim
<1>. QED  BY <1>1, <1>2, <1>3, PTL

(* A formula without x moves out of a conjunction. *)
THEOREM Conjunction == (\EE x : P /\ F(x)) <=> P /\ \EE x : F(x)
<1>1. (\EE x : P /\ F(x)) => P /\ \EE x : F(x)
  <2>1. ASSUME NEW VARIABLE x PROVE P /\ F(x) => P /\ \EE z : F(z)
    <3>1. F(x) => \EE z : F(z)  BY EEIntro
    <3>. QED  BY <3>1, PTL
  <2>. QED  BY <2>1, EEElim
<1>2. (\EE x : F(x)) => (P => \EE x : P /\ F(x))
  <2>1. ASSUME NEW VARIABLE x PROVE F(x) => (P => \EE z : P /\ F(z))
    <3>1. F(x) /\ P => P /\ F(x)  OBVIOUS
    <3>. QED  BY <3>1, EEIntro
  <2>. QED  BY <2>1, EEElim
<1>. QED  BY <1>1, <1>2, PTL

(* The other direction for /\ is false: two behaviors of x may not agree.
   (\EE x : F(x)) /\ (\EE x : G(x)) => \EE x : F(x) /\ G(x)  is not a law. *)

(* A state function may be given a name: this is EEIntro alone. *)
THEOREM Name == \EE x : [](x = y + 1)
<1>1. y + 1 = y + 1  OBVIOUS
<1>2. [](y + 1 = y + 1)  BY <1>1, PTL
<1>. QED  BY <1>2, EEIntro

(* \AA is the dual of \EE. *)
THEOREM Duality == (\AA x : F(x)) <=> ~\EE x : ~F(x)
<1>1. (\AA x : F(x)) => ~\EE x : ~F(x)
  <2>1. ASSUME NEW VARIABLE x PROVE ~F(x) => ~\AA z : F(z)
    <3>1. (\AA z : F(z)) => F(x)  BY AAElim
    <3>. QED  BY <3>1, PTL
  <2>2. (\EE x : ~F(x)) => ~\AA z : F(z)  BY <2>1, EEElim
  <2>. QED  BY <2>2, PTL
<1>2. (~\EE x : ~F(x)) => \AA x : F(x)
  <2>1. ASSUME NEW VARIABLE x PROVE (~\EE z : ~F(z)) => F(x)
    <3>1. ~F(x) => \EE z : ~F(z)  BY EEIntro
    <3>. QED  BY <3>1, PTL
  <2>. QED  BY <2>1, AAIntro
<1>. QED  BY <1>1, <1>2, PTL
=======================================================================
