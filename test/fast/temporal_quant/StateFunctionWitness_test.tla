---- MODULE StateFunctionWitness_test ----
(* EEIntro and AAElim with state functions instead of variables. *)
EXTENDS Naturals, TLAPS
VARIABLES x, y, m
CONSTANT K, Op(_, _)

THEOREM ASSUME \AA a : [](a = a) PROVE [](<<x, y>> = <<x, y>>)
BY AAElim

THEOREM ASSUME NEW c, [](c = 0) PROVE \EE h : [](h = 0)
BY EEIntro

(* the same state function for two variables, and a constant *)
THEOREM ASSUME x + 1 = 1 /\ [][(x + 1)' = x + 1 /\ K = K]_<<x + 1, K>>
        PROVE  \EE a, b : a = 1 /\ [][a' = b /\ K = K]_<<b, K>>
BY EEIntro

(* the instances contain declared operators, tuples and definitions *)
Init(v, h) == h = v[1]
Next(v, h) == h' = v'[1]
Hist(v, h) == Init(v, h) /\ [][Next(v, h)]_<<v, h>>
THEOREM Pairs == \AA v : \EE h : Hist(v, h)
  OMITTED
THEOREM \EE h : Hist(<<x, m>>, h)
BY Pairs, AAElim
THEOREM \A c \in Nat : \EE h : Hist(<<Op(x, c), y>>, h)
<1>1. TAKE c \in Nat
<1> QED BY Pairs, AAElim

(* the conclusion of an implication gives the premise of another one *)
P(a) == [](a = a)
LEMMA L1 == x = 0 => x = 1  OMITTED
LEMMA L2 == x = 1 => \AA a : P(a)  OMITTED
THEOREM x = 0 => P(Op(x, y))
BY L1, L2, AAElim

(* a bound variable that is primed inside an ENABLED formula: the witness
   can be a variable that is not primed there *)
THEOREM ASSUME \AA a : [](x = x /\ ENABLED (a' = a)) PROVE [](x = x /\ ENABLED (y' = y))
BY AAElim
====
stderr: All [0-9]+ obligations proved
