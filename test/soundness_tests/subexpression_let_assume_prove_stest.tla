---- MODULE subexpression_let_assume_prove_stest ----
(* The h of R is that of the LET, so that R is 1 = 2, and not the later one. *)
EXTENDS TLAPS
THEOREM T == ASSUME TRUE PROVE LET h == 1 IN (h = 2) \/ TRUE
  OBVIOUS
h == 2
R == T!2!1!1
THEOREM R
  BY DEF R, h
====
