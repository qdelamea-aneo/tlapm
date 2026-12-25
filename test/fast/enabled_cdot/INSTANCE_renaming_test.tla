---- MODULE INSTANCE_renaming_test ----
(* The module Inner is instantiated by a renaming of its variables.  For
   each of its definitions E0, ..., E39, which use ENABLED and \cdot in
   different ways, the instantiated definition must be equivalent to the
   same formula written with the variables of this module.  Both sides are
   expanded to quantified formulas.  (A differential test: it shows that the
   instance and the formula are treated alike, not that both are right.) *)
EXTENDS Naturals, TLAPS

---- MODULE Inner ----
EXTENDS Naturals
VARIABLES x, w

St == x + 1
Ac == x' = x + 1
Bc == w' = x
P(u) == u'
Q(u) == u = x'
K(u) == 1
Two(Op(_)) == Op(x) /\ Op(w)
vars == <<x, w>>
En0 == ENABLED (x' # x /\ w' = x)
E0 == ENABLED (x' = w)
E1 == ENABLED (x' = w')
E2 == ENABLED (St' = w)
E3 == ENABLED (Ac /\ Bc)
E4 == ENABLED (Ac \/ x' = St')
E5 == ENABLED (P(x) = w /\ P(St) = 3)
E6 == ENABLED (Q(w) /\ Q(St))
E7 == ENABLED (K(x') = x')
E8 == ENABLED (Two(LAMBDA u : u' = 1))
E9 == ENABLED (UNCHANGED vars)
E10 == ENABLED ([Ac]_vars)
E11 == ENABLED (<<Ac>>_vars)
E12 == ENABLED (<<Ac>>_w)
E13 == ENABLED (LET t == x' IN t = w /\ t # x)
E14 == ENABLED (\E i \in {x'} : i = w')
E15 == ENABLED (x' = CHOOSE i : i = w')
E16 == ENABLED (IF x' = 1 THEN w' = 2 ELSE w' = x)
E17 == ENABLED ([i \in {1} |-> x]' = w')
E18 == ENABLED (x' = [w EXCEPT ![1] = x'])
E19 == ENABLED (x' = 1 /\ ENABLED (w' = x))
E20 == ENABLED (x' = 1 /\ (ENABLED (w' = x))')
E21 == ENABLED (x' = 1 /\ En0)
E22 == ENABLED (x' = 1 /\ En0')
E23 == ENABLED (En0' /\ ~En0)
E24 == (x' = 1) \cdot (x' = x /\ w' = w)
E25 == (x' = 1 /\ w' = w) \cdot (x' = x + w)
E26 == Ac \cdot Ac
E27 == Ac \cdot (Bc /\ x' = St)
E28 == ENABLED (Ac \cdot Ac)
E29 == ENABLED ((x' = 1) \cdot (En0 /\ x' = x))
E30 == (x' = 1) \cdot (En0 /\ x' = x /\ w' = w)
E31 == (x' = 1) \cdot (En0' /\ x' = x /\ w' = w)
E32 == (En0 /\ x' = 1) \cdot (x' = x /\ w' = w)
E33 == ENABLED (x' \in {St, St'})
E34 == ENABLED (vars' # vars)
E35 == ENABLED (<<x, w>>' = <<w, x>>)
E36 == (ENABLED (x' = w))'
E37 == ENABLED (CASE x' = 1 -> w' = 2 [] OTHER -> w' = x')
E38 == ENABLED ({x'} = {w'} /\ x' \notin {x})
E39 == ENABLED (\A i \in {x} : i' = w')
====

VARIABLES y, z
I == INSTANCE Inner WITH x <- y, w <- z

St == y + 1
Ac == y' = y + 1
Bc == z' = y
P(u) == u'
Q(u) == u = y'
K(u) == 1
Two(Op(_)) == Op(y) /\ Op(z)
vars == <<y, z>>
En0 == ENABLED (y' # y /\ z' = y)
THEOREM T0 == I!E0 <=> (ENABLED (y' = z))
BY ExpandENABLED, ExpandCdot DEF I!E0, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T1 == I!E1 <=> (ENABLED (y' = z'))
BY ExpandENABLED, ExpandCdot DEF I!E1, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T2 == I!E2 <=> (ENABLED (St' = z))
BY ExpandENABLED, ExpandCdot DEF I!E2, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T3 == I!E3 <=> (ENABLED (Ac /\ Bc))
BY ExpandENABLED, ExpandCdot DEF I!E3, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T4 == I!E4 <=> (ENABLED (Ac \/ y' = St'))
BY ExpandENABLED, ExpandCdot DEF I!E4, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T5 == I!E5 <=> (ENABLED (P(y) = z /\ P(St) = 3))
BY ExpandENABLED, ExpandCdot DEF I!E5, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T6 == I!E6 <=> (ENABLED (Q(z) /\ Q(St)))
BY ExpandENABLED, ExpandCdot DEF I!E6, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T7 == I!E7 <=> (ENABLED (K(y') = y'))
BY ExpandENABLED, ExpandCdot DEF I!E7, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T8 == I!E8 <=> (ENABLED (Two(LAMBDA u : u' = 1)))
BY ExpandENABLED, ExpandCdot DEF I!E8, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T9 == I!E9 <=> (ENABLED (UNCHANGED vars))
BY ExpandENABLED, ExpandCdot DEF I!E9, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T10 == I!E10 <=> (ENABLED ([Ac]_vars))
BY ExpandENABLED, ExpandCdot DEF I!E10, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T11 == I!E11 <=> (ENABLED (<<Ac>>_vars))
BY ExpandENABLED, ExpandCdot DEF I!E11, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T12 == I!E12 <=> (ENABLED (<<Ac>>_z))
BY ExpandENABLED, ExpandCdot DEF I!E12, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T13 == I!E13 <=> (ENABLED (LET t == y' IN t = z /\ t # y))
BY ExpandENABLED, ExpandCdot DEF I!E13, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T14 == I!E14 <=> (ENABLED (\E i \in {y'} : i = z'))
BY ExpandENABLED, ExpandCdot DEF I!E14, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T15 == I!E15 <=> (ENABLED (y' = CHOOSE i : i = z'))
BY ExpandENABLED, ExpandCdot DEF I!E15, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T16 == I!E16 <=> (ENABLED (IF y' = 1 THEN z' = 2 ELSE z' = y))
BY ExpandENABLED, ExpandCdot DEF I!E16, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T17 == I!E17 <=> (ENABLED ([i \in {1} |-> y]' = z'))
BY ExpandENABLED, ExpandCdot DEF I!E17, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T18 == I!E18 <=> (ENABLED (y' = [z EXCEPT ![1] = y']))
BY ExpandENABLED, ExpandCdot DEF I!E18, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T19 == I!E19 <=> (ENABLED (y' = 1 /\ ENABLED (z' = y)))
BY ExpandENABLED, ExpandCdot DEF I!E19, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T20 == I!E20 <=> (ENABLED (y' = 1 /\ (ENABLED (z' = y))'))
BY ExpandENABLED, ExpandCdot DEF I!E20, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T21 == I!E21 <=> (ENABLED (y' = 1 /\ En0))
BY ExpandENABLED, ExpandCdot DEF I!E21, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T22 == I!E22 <=> (ENABLED (y' = 1 /\ En0'))
BY ExpandENABLED, ExpandCdot DEF I!E22, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T23 == I!E23 <=> (ENABLED (En0' /\ ~En0))
BY ExpandENABLED, ExpandCdot DEF I!E23, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T24 == I!E24 <=> ((y' = 1) \cdot (y' = y /\ z' = z))
BY ExpandENABLED, ExpandCdot DEF I!E24, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T25 == I!E25 <=> ((y' = 1 /\ z' = z) \cdot (y' = y + z))
BY ExpandENABLED, ExpandCdot DEF I!E25, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T26 == I!E26 <=> (Ac \cdot Ac)
BY ExpandENABLED, ExpandCdot DEF I!E26, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T27 == I!E27 <=> (Ac \cdot (Bc /\ y' = St))
BY ExpandENABLED, ExpandCdot DEF I!E27, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T28 == I!E28 <=> (ENABLED (Ac \cdot Ac))
BY ExpandENABLED, ExpandCdot DEF I!E28, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T29 == I!E29 <=> (ENABLED ((y' = 1) \cdot (En0 /\ y' = y)))
BY ExpandENABLED, ExpandCdot DEF I!E29, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T30 == I!E30 <=> ((y' = 1) \cdot (En0 /\ y' = y /\ z' = z))
BY ExpandENABLED, ExpandCdot DEF I!E30, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T31 == I!E31 <=> ((y' = 1) \cdot (En0' /\ y' = y /\ z' = z))
BY ExpandENABLED, ExpandCdot DEF I!E31, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T32 == I!E32 <=> ((En0 /\ y' = 1) \cdot (y' = y /\ z' = z))
BY ExpandENABLED, ExpandCdot DEF I!E32, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T33 == I!E33 <=> (ENABLED (y' \in {St, St'}))
BY ExpandENABLED, ExpandCdot DEF I!E33, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T34 == I!E34 <=> (ENABLED (vars' # vars))
BY ExpandENABLED, ExpandCdot DEF I!E34, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T35 == I!E35 <=> (ENABLED (<<y, z>>' = <<z, y>>))
BY ExpandENABLED, ExpandCdot DEF I!E35, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T36 == I!E36 <=> ((ENABLED (y' = z))')
BY ExpandENABLED, ExpandCdot DEF I!E36, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T37 == I!E37 <=> (ENABLED (CASE y' = 1 -> z' = 2 [] OTHER -> z' = y'))
BY ExpandENABLED, ExpandCdot DEF I!E37, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T38 == I!E38 <=> (ENABLED ({y'} = {z'} /\ y' \notin {y}))
BY ExpandENABLED, ExpandCdot DEF I!E38, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
THEOREM T39 == I!E39 <=> (ENABLED (\A i \in {y} : i' = z'))
BY ExpandENABLED, ExpandCdot DEF I!E39, St, Ac, Bc, P, Q, K, Two, vars, En0, I!St, I!Ac, I!Bc, I!P, I!Q, I!K, I!Two, I!vars, I!En0
====
