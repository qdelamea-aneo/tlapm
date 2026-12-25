---- MODULE operator_argument_prime_stest ----
(* A lemma about constants c does not say that O2(G, y), that is y', equals
   O2(H, y), that is y. *)
EXTENDS TLAPS
VARIABLE y
G(u) == u'
H(u) == u
O2(F(_), v) == F(v)
THEOREM L == \A c : G(c) = H(c)
  BY DEF G, H
THEOREM T == O2(G, y) = O2(H, y)
  BY L
THEOREM Bad == y' = y
  BY T DEF O2, G, H
====
