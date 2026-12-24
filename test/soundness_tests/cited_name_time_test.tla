---- MODULE cited_name_time_test ----

\* Citations of names that hold at all times, in the scope of an assumption
\* about the current state.

EXTENDS TLAPS

CONSTANT k
VARIABLE x

---- MODULE K ----
CONSTANT c
ASSUME CA == c = 0
====

ASSUME KA == k = 0

INSTANCE K WITH c <- k

\* An assumption of an instantiated module, for a constant.
THEOREM ASSUME x = 0 PROVE [](k = 0)
BY KA, CA, PTL

\* An earlier theorem.
THEOREM T == x = x
OBVIOUS

THEOREM ASSUME x = 0 PROVE [](x = x)
BY T, PTL

\* An earlier step.
THEOREM ASSUME NEW CONSTANT j PROVE x = 0 => [](x = x)
<1>1. x = x
  OBVIOUS
<1>2. ASSUME x = 0 PROVE [](x = x)
  BY <1>1, PTL
<1> QED
  BY <1>2

\* A theorem in its own proof.  Its statement holds always if it holds now.
THEOREM U == [](x = x)
<1>1. [](x = x)
  BY T, PTL
<1>2. ASSUME x = 0 PROVE [][](x = x)
  <2>1. U
    BY <1>1
  <2> QED
    BY <1>1, U, PTL
<1> QED
  BY <1>1

====
