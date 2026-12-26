---------------------------- MODULE NegStutterSet ----------------------------
(* Negative controls for the library module AuxStutterSet: both theorems of   *)
(* this module are FALSE.                                                     *)
(*   InfiniteSet   an infinite set cannot be emptied one element at a time.   *)
(*   NotEmptied    x changes only when q is empty, not at any time.           *)
EXTENDS FiniteSetTheorems, TLAPS

N == INSTANCE AuxStutterSet WITH InitTasks <- LAMBDA u : {}, Tasks <- LAMBDA u, w : Nat
THEOREM InfiniteSet == \AA x : \EE q : N!StutterSet(x, q)
<1>1. ASSUME NEW VARIABLE x PROVE \EE q : N!StutterSet(x, q)
  <2>1. N!Finite(x) => \EE q : N!StutterSet(x, q)  BY N!StutterSetExists, AAElim
  <2>0. \A T : N!IsFiniteSet(T) <=> IsFiniteSet(T)  BY DEF N!IsFiniteSet, IsFiniteSet
  <2>2. N!FiniteInit(x)  BY <2>0, FS_EmptySet DEF N!FiniteInit
  <2>3. N!FiniteNext(x)  BY <2>0 DEF N!FiniteNext                      (* FAILS *)
  <2>. QED BY <2>1, <2>2, <2>3, PTL DEF N!Finite
<1>. QED BY <1>1, AAIntro

Two == INSTANCE AuxStutterSet WITH InitTasks <- LAMBDA u : {1, 2}, Tasks <- LAMBDA u, w : {1, 2}
THEOREM NotEmptied ==
  ASSUME NEW VARIABLE x, NEW VARIABLE q
  PROVE  Two!StutterSet(x, q) => [][x' # x => q = {1, 2}]_<<q, x>>
<1>1. [Two!StutterSetNext(x, q)]_<<q, x>> => [x' # x => q = {1, 2}]_<<q, x>>
  BY DEF Two!StutterSetNext                                             (* FAILS *)
<1>. QED BY <1>1, PTL DEF Two!StutterSet
================================================================================
