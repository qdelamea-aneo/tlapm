----------------------------- MODULE NegStutterSet -----------------------------
(* Negative controls for the library module AuxStutterSet: every theorem of    *)
(* this module is FALSE (the second one unless S is always empty).             *)
(*   InfiniteSet   an infinite set cannot be emptied one element at a time.    *)
(*   NotEmptied    x changes only when q is empty, not at any time.            *)
EXTENDS AuxStutterSet

N == INSTANCE AuxStutterSetT WITH S0 <- LAMBDA u : {}, S <- LAMBDA u, w : Nat
THEOREM InfiniteSet == \AA x : \EE q : N!Drop(x, q)
<1>1. ASSUME NEW VARIABLE x PROVE \EE q : N!Drop(x, q)
  <2>1. N!Finite(x) => \EE q : N!Drop(x, q)  BY N!StutterSet, AAElim
  <2>2. N!Fin0(x) /\ N!FinA(x)
    BY FS_EmptySet DEF N!Fin0, N!FinA, N!IsFiniteSet, IsFiniteSet
  <2>. QED BY <2>1, <2>2, PTL DEF N!Finite, N!Fin0, N!FinA
<1>. QED BY <1>1, AAIntro

THEOREM NotEmptied ==
  ASSUME NEW VARIABLE x, NEW VARIABLE q
  PROVE  Drop(x, q) => [][x' # x => q' = q]_<<q, x>>
<1>1. [DropA(x, q)]_<<q, x>> => [x' # x => q' = q]_<<q, x>>  BY DEF DropA
<1>. QED BY <1>1, PTL DEF Drop
================================================================================
