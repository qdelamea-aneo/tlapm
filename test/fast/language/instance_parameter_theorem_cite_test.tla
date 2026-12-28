---- MODULE instance_parameter_theorem_cite_test ----
(* BY I(y)!T, where I has a parameter, cites the theorem T of the instance for
   the argument y.  If the module has an assumption that is not known here, the
   theorem holds only under it. *)
EXTENDS Integers, TLAPS
---- MODULE Plain ----
EXTENDS TLAPS
CONSTANT P(_)
VARIABLE x
THEOREM S == P(x)
  PROOF OMITTED
THEOREM U == ASSUME NEW z, P(z) PROVE P(x) /\ P(z)
  PROOF OMITTED
THEOREM E == ENABLED (x' # x)
  PROOF OMITTED
====
---- MODULE Assumes ----
CONSTANTS c, P(_)
VARIABLE x
ASSUME Hc == c = 0
THEOREM S == P(x)
  PROOF OMITTED
====
---- MODULE Nests ----
EXTENDS TLAPS
CONSTANTS d, P(_)
VARIABLE v
J(a) == INSTANCE Assumes WITH c <- d, x <- a
====
CONSTANTS e, k, P(_)
ASSUME Hk == k = 0
VARIABLE y
I(a) == INSTANCE Plain WITH x <- a
K(a) == INSTANCE Assumes WITH c <- e, x <- a
KK(a) == INSTANCE Assumes WITH c <- a, x <- y
N(a) == INSTANCE Nests WITH d <- a, v <- y
THEOREM P(y)
  BY I(y)!S
THEOREM ASSUME NEW q, P(q) PROVE P(y + 1)
  BY I(y + 1)!U
THEOREM [](I(y)!E)
  BY I(y)!E, PTL
THEOREM ASSUME e = 0 PROVE P(y)
  BY K(y)!S
THEOREM ASSUME e = 0 PROVE K(y)!S
<1> USE K(y)!S
<1> HIDE K(y)!S
<1> QED
  BY K(y)!S
THEOREM P(y)
  BY KK(k)!S
THEOREM ASSUME e = 0 PROVE P(y)
  BY N(e)!J(y)!S
THEOREM P(y)
  BY N(k)!J(y)!S
====
stderr: obligations proved
nostderr: status:failed
