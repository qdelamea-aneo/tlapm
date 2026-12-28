-------------------------------- MODULE Refus --------------------------------
(* Les deux conditions du chapitre 3.  Les etapes marquees REFUSE sont        *)
(* fausses, et tlapm les refuse ; tout le reste est prouve.                   *)
EXTENDS Integers, TLAPS
VARIABLE y

(* 1. Elimination vers une formule sensible au begaiement.                    *)
Avant(x) == x = 0 /\ [][x = 0 => x' = 1 /\ y' = y]_<<x, y>>

THEOREM PasSansY == ASSUME \EE x : Avant(x) PROVE y' = y
<1>1. ASSUME NEW VARIABLE x, Avant(x) PROVE y' = y
  <2>1. x = 0 /\ [x = 0 => x' = 1 /\ y' = y]_<<x, y>> => y' = y  OBVIOUS
  <2>. QED  BY <1>1, <2>1, PTL DEF Avant
<1>. QED  BY <1>1, EEElim                                      (* REFUSE *)

(* 2. Introduction d'une variable qui est dans ENABLED.                       *)
THEOREM Bloque == \EE x : []~ENABLED (x' # x /\ y' = y)
<1>1. ~ENABLED (y' # y /\ y' = y)  BY ExpandENABLED
<1>2. []~ENABLED (y' # y /\ y' = y)  BY <1>1, PTL
<1>. QED  BY <1>2, EEIntro                                     (* REFUSE *)

(* La negation de la formule precedente est un theoreme.                      *)
THEOREM Contraire == ~\EE x : []~ENABLED (x' # x /\ y' = y)
<1>1. ASSUME NEW VARIABLE x PROVE ~[]~ENABLED (x' # x /\ y' = y)
  <2>1. ENABLED (x' # x /\ y' = y)
    <3>1. \E a, b : a # x /\ b = y
      <4>1. (IF x = 0 THEN 1 ELSE 0) # x  OBVIOUS
      <4>. QED  BY <4>1
    <3>. QED  BY <3>1, ExpandENABLED
  <2>. QED  BY <2>1, PTL
<1>. QED  BY <1>1, EEElim
==============================================================================
