---- MODULE EEElim_test ----
(* The rule EEElim: accepted shapes. *)
EXTENDS TLAPS
VARIABLES x, y

H(h) == [](h = x) /\ [](h = 0)
G == [](x = 0)

(* a theorem as the fact, in the implication form *)
LEMMA L == ASSUME NEW VARIABLE h PROVE H(h) => G
<1>1. h = x /\ h = 0 => x = 0  OBVIOUS
<1> QED BY <1>1, PTL DEF H, G

(* the \EE formula is the antecedent of the goal; definitions stay folded *)
THEOREM T1 == (\EE h : H(h)) => G
BY L, EEElim

(* a step as the fact, in the assumption form; the \EE formula is a step *)
THEOREM T2 == ASSUME \EE h : H(h) PROVE G
<1>1. \EE h : H(h)  BY PTL
<1>2. ASSUME NEW VARIABLE h, H(h) PROVE G  BY <1>2, L, PTL
<1> QED BY <1>1, <1>2, EEElim

(* the SUFFICES form *)
THEOREM T3 == ASSUME \EE h : H(h) PROVE x = 0
<1>1. SUFFICES ASSUME NEW VARIABLE h, H(h) PROVE x = 0
  BY EEElim
<1>2. h = x /\ h = 0 => x = 0  OBVIOUS
<1> QED BY <1>1, <1>2, PTL DEF H

(* several variables; bulleted list against separate hypotheses in another
   order; the name of the bound variables does not matter *)
THEOREM T4 == (\EE a, b : /\ [](a = x)
                          /\ [](b = a)
                          /\ [](b = 0)) => G
<1>1. ASSUME NEW VARIABLE p, NEW VARIABLE q, [](q = 0), [](p = x) /\ [](q = p)
      PROVE  G
  <2>1. q = 0 /\ p = x /\ q = p => x = 0  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL DEF G
<1> QED BY <1>1, EEElim

(* goal A => G: the antecedent A is a side hypothesis of the fact, and the
   \EE formula is known under a condition that is a usable fact *)
LEMMA L5 == ASSUME NEW VARIABLE h
            PROVE  H(h) /\ [](y = 1) /\ [](y = 0) => [](x = 0 /\ y # y)
<1>1. y = 1 /\ y = 0 => x = 0 /\ y # y  OBVIOUS
<1> QED BY <1>1, PTL

THEOREM T5 == ASSUME [](y = 0), [](y = 0) => \EE h : H(h)
              PROVE  [](y = 1) => [](x = 0 /\ y # y)
BY L5, EEElim

(* a PROVED action-level fact in the context is harmless, and can be a side
   hypothesis of the fact *)
THEOREM T6 == (\EE h : H(h)) => G
<1>1. x' = x \/ x' # x  OBVIOUS
<1>2. ASSUME NEW VARIABLE h PROVE H(h) /\ (x' = x \/ x' # x) => G
  BY L, PTL
<1> QED BY <1>1, <1>2, EEElim

(* an equation may be written in either direction *)
THEOREM T7 == (\EE h : H(h)) => G
<1>1. ASSUME NEW VARIABLE h, [](x = h), [](0 = h) PROVE G
  <2>1. x = h /\ 0 = h => x = 0  OBVIOUS
  <2> QED BY <1>1, <2>1, PTL DEF G
<1> QED BY <1>1, EEElim
====
stderr: All [0-9]+ obligations proved
