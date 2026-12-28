---- MODULE instance_parameter_theorem_levels_test ----
(* BY I(e)!T is refused if the level of e is too high for the module: through a
   definition, under a prime, and with the temporal rules.  SANY refuses these
   arguments.  The theorem of a constant module holds for all of them, under
   the assumptions of the module. *)
EXTENDS Integers, TLAPS
---- MODULE M ----
CONSTANT c
VARIABLE x
THEOREM T == c' = c
  PROOF OMITTED
THEOREM B == c = 0 => [](c = 0)
  PROOF OMITTED
====
---- MODULE N ----
CONSTANT c
THEOREM T == c' = c
  PROOF OMITTED
====
---- MODULE K ----
EXTENDS Integers
CONSTANT c
ASSUME H == c = 0
THEOREM T == c + 1 = 1
  PROOF OMITTED
====
VARIABLE y
CONSTANT d
Y == y
I(a) == INSTANCE M WITH c <- a, x <- y
J(a) == INSTANCE N WITH c <- a
L(a) == INSTANCE K WITH c <- a
(* One obligation of each of these fails. *)
THEOREM W1 == Y' = Y
  BY I(Y)!T
THEOREM W2 == y' = y
  BY J(y)!T
THEOREM W3 == ASSUME NEW STATE s PROVE s' = s
  BY I(s)!T
THEOREM W4 == y = 0 => [](y = 0)
  BY I(y)!B, PTL
THEOREM W5 == ASSUME y = 0 PROVE y' + 1 = 1
  BY L(y')!T
THEOREM W6 == y = 0 => [](y + 1 = 1)
  BY L(y)!T, PTL
(* These are proved. *)
THEOREM R1 == d' = d
  BY I(d)!T
THEOREM R2 == ASSUME y' = 0 PROVE y' + 1 = 1
  BY L(y')!T
THEOREM R3 == [](y = 0) => [](y + 1 = 1)
<1>1. y = 0 => y + 1 = 1
  BY L(y)!T
<1> QED
  BY <1>1, PTL
====
parser: tlapm
stderr: 6/23 obligations failed
