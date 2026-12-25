---- MODULE operator_argument_enabled_stest ----
(* As lambda_parameter_prime_stest, with the operator passed by its name.  L is
   valid: for a constant c, G(c) is TRUE.  Op(G) is ENABLED (x' # x'), that is
   FALSE, so T is false. *)
EXTENDS TLAPS
VARIABLE x
G(u) == ENABLED (x' # u')
H(u) == TRUE
Op(F(_)) == F(x)
THEOREM C == ASSUME NEW P(_), NEW Q(_), \A c : P(c) = Q(c) PROVE Op(P) = Op(Q) BY DEF Op
THEOREM L == \A c : G(c) = H(c) BY ExpandENABLED DEF G, H
THEOREM T == Op(G) = Op(H) BY L, C, Isa
THEOREM N == ~Op(G) BY ExpandENABLED DEF Op, G
THEOREM Bad == FALSE BY T, N DEF Op, H
====
