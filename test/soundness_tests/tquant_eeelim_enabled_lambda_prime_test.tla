---- MODULE tquant_eeelim_enabled_lambda_prime_test ----
(* An assumption that is an action in the disguise of an ENABLED formula.

   The module M below has D == ENABLED (x' = x /\ c # x).  The instance
   with c <- y', x <- y is not legal and is rejected (this is what the
   test checks; issue 213).  If it were accepted, it would turn D into the intermediate form of ENABLED with the bound variable
   as the parameter of a LAMBDA, in whose body the prime of y' remains:
   I!D is the ACTION ~(y' = y) (lemma DL), not a state predicate.  The
   assumption []I!D of the theorem A1 is therefore not invariant under
   stuttering, and EEElim must refuse it.

   The theorem A2 is false: let y = 0, 1, 2, 3, ... (y changes at every
   step).  [](~(y' = y)) holds.  \EE u : E(u) holds: the behavior with
   y = 0, 0, 1, 1, 2, 2, ... differs from the first one by stuttering
   steps only, and u can be chosen to change exactly at its steps that
   leave y unchanged (u = 0, 1, 1, 0, 0, 1, 1, ...).

   The refusal by EEElim of such an ENABLED formula is tested by a unit
   test in src/expr/e_tquant.ml. *)
EXTENDS TLAPS

---- MODULE M ----
CONSTANT c
VARIABLE x
D == ENABLED (x' = x /\ c # x)
====

VARIABLE y
I == INSTANCE M WITH c <- y', x <- y
E(u) == [][~(u' = u) => y' = y]_u /\ []<><<~(u' = u)>>_u

LEMMA DL == I!D <=> ~(y' = y)
BY ExpandENABLED DEF I!D

THEOREM A1 == ASSUME []I!D, \EE u : E(u) PROVE FALSE
<1>1. ASSUME NEW VARIABLE u, E(u) PROVE FALSE
  <2>1. []~(y' = y)  BY DL, PTL
  <2> QED BY <1>1, <2>1, PTL DEF E
<1> QED BY <1>1, EEElim

THEOREM A2 == [](~(y' = y)) => ~(\EE u : E(u))
<1>1. [](~(y' = y)) => []I!D  BY DL, PTL
<1> QED BY <1>1, A1, PTL
====
result: 3
stderr: Level error in instantiating module 'M': .* substituted for 'c' is 2
sany-rejects: Level error in instantiating module 'M':
