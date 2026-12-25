---- MODULE operator_argument_leibniz_test ----
(* An operator passed by its name to another operator, where the first-order
   reading is correct. *)
EXTENDS TLAPS
VARIABLES x, y
G(u) == u'
H(u) == u
Op(F(_)) == F(x)
THEOREM Op(G) = Op(G)  OBVIOUS
THEOREM Op(H) = Op(LAMBDA a : H(a))  BY DEF H, Op
THEOREM Op(H)' = Op(H)'  OBVIOUS
THEOREM ASSUME NEW K(_), \A c : K(c) = H(c) PROVE Op(K) = Op(H)  BY DEF Op
====
stderr: All [0-9]+ obligations proved
nostderr: obligations failed
