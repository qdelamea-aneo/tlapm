---- MODULE LeadingFact_test ----
(* A fact ASSUME P, NEW VARIABLE h, ... PROVE ... with a hypothesis in
   front of the declaration of its variables.  This is the form in which
   a lemma of an instantiated module is imported when that module has an
   ASSUME:
       ASSUME K \in Nat, NEW VARIABLE h PROVE I!H(h) => I!G
   The leading hypothesis must be a usable fact (or an antecedent of the
   goal), like a side hypothesis. *)
EXTENDS TLAPS, Naturals

---- MODULE Inner ----
EXTENDS TLAPS, Naturals
CONSTANT N
ASSUME NAssm == N \in Nat
VARIABLE v
H(h) == [](h = v) /\ [](h = N)
G == [](v = N)
LEMMA L == ASSUME NEW VARIABLE h PROVE H(h) => G
<1>1. h = v /\ h = N => v = N  OBVIOUS
<1> QED BY <1>1, PTL DEF H, G
LEMMA W == ASSUME NEW VARIABLE h, [](h = N) PROVE [](h \in Nat)
<1>1. h = N => h \in Nat  BY NAssm
<1> QED BY <1>1, PTL
THEOREM Here == (\EE h : H(h)) => G
BY L, EEElim
====

CONSTANT K
ASSUME KAssm == K \in Nat
VARIABLES w, u
I == INSTANCE Inner WITH N <- K, v <- w

(* the lemma of the instance as the fact of EEElim *)
THEOREM T1 == (\EE h : I!H(h)) => I!G
BY I!L, KAssm, EEElim

(* the assumption of the instantiated module as an antecedent of the goal *)
THEOREM T2 == K \in Nat /\ (\EE h : I!H(h)) => I!G
BY I!L, EEElim

(* AAIntro *)
THEOREM T3 == \AA h : I!H(h) => I!G
BY I!L, KAssm, AAIntro

(* EEIntro with a state function (here a constant) as witness *)
THEOREM T4 == \EE h : [](h \in Nat)
BY I!W, KAssm, EEIntro

(* a step of the current proof with a hypothesis before its variable; the
   hypothesis is an assumption of the theorem, which is invariant under
   stuttering *)
THEOREM T5 == ASSUME [](u = 0) PROVE (\EE h : [](h = u)) => [](u = 0)
<1>1. ASSUME [](u = 0), NEW VARIABLE h, [](h = u) PROVE [](u = 0)
  BY <1>1
<1> QED BY <1>1, EEElim

(* two leading hypotheses, one a proved fact and one an antecedent *)
THEOREM T6 == [](u = 0) => ((\EE h : [](h = u)) => [](u = 0) /\ K \in Nat)
<1>1. ASSUME K \in Nat, [](u = 0), NEW VARIABLE h, [](h = u)
      PROVE  [](u = 0) /\ K \in Nat
  BY <1>1
<1>2. [](u = 0) /\ (\EE h : [](h = u)) => [](u = 0) /\ K \in Nat
  BY <1>1, KAssm, EEElim
<1> QED BY <1>2
====
stderr: All [0-9]+ obligations proved
