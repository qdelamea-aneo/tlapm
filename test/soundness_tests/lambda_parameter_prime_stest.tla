---- MODULE lambda_parameter_prime_stest ----
(* A lemma about constants c is not a lemma about the parameter of a LAMBDA:
   Op(LAMBDA a : G(a)) is y', and Op(LAMBDA a : a) is y.  T and Bad are false
   for a step that changes y. *)
EXTENDS TLAPS
VARIABLE y
G(u) == u'
Op(F(_)) == F(y)
THEOREM L == \A c : G(c) = c BY DEF G
THEOREM T == Op(LAMBDA a : G(a)) = Op(LAMBDA a : a) BY L
THEOREM Bad == y' = y BY T DEF Op, G
====
