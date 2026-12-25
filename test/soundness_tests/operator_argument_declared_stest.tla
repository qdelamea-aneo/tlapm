---- MODULE operator_argument_declared_stest ----
(* The assumption is about constants c.  With ENABLED (u' # x') for S(u) in
   place of the declared operator, S need not be a function of the value of its
   argument, and the conclusion can be false. *)
EXTENDS TLAPS
VARIABLE x
H(u) == u
Op(F(_)) == F(x)
THEOREM C == ASSUME NEW P(_), NEW Q(_), \A c : P(c) = Q(c) PROVE Op(P) = Op(Q)
  BY DEF Op
THEOREM ASSUME NEW STATE S(_), \A c : S(c) = c PROVE Op(S) = Op(H)
  BY C DEF H
====
