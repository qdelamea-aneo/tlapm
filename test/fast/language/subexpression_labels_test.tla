---- MODULE subexpression_labels_test ----
(* Names of subexpressions that lead into LET definitions and under bound
   variables: labels, their arguments, and F!1!@. *)
EXTENDS TLAPS
a == {}
b == {{}}
App(F(_)) == F(1)
Ap2(F(_,_)) == F(a, b)
O1 == LET z == a IN \A u : z = {}
O2 == LET z == a  w == b IN lab2 :: (z = {} /\ w = {{}})
O3 == LET z == a  w == b IN \A u : lab(u) :: (u = z /\ w = {{}})
O4(p) == LET z == p  w == b IN \A u : \E v : l(v, u) :: LET q == v IN (u = z /\ q = w)
O5(p) == LET z == p IN \A u : LET w == <<u, z>> IN \E v : LET r == <<w, v>> IN l(u, v) :: (r = <<<<a, a>>, b>>)
O6 == \A u : LET F(s) == <<s, u>> IN \E v \in {u} : l(v, u) :: (F(v) = <<a, b>>)
O7 == LET z == a  w == b  G(s, t) == <<s, t, z, w>> IN \A u, v : G(u, v) = <<a, b, a, b>>
THEOREM G1 == App(O1!1!@) BY DEF App, a, b
THEOREM G2 == O2!lab2!1 /\ O2!lab2!2 BY DEF a, b
THEOREM G3 == O3!lab(a) BY DEF a, b
THEOREM G4 == O3!1!(a) BY DEF a, b
THEOREM G5 == O3!lab(a)!1 /\ ~O3!lab(b)!1 /\ O3!lab(b)!2 BY DEF a, b
THEOREM G6 == O4(a)!l(b, a) BY DEF a, b
THEOREM G7 == O4(a)!l(b, a)!1!2 /\ O4(b)!l(b, a)!1!2 /\ ~O4(b)!l(b, a)!1!1 BY DEF a, b
THEOREM G8 == O5(a)!l(a, b) BY DEF a, b
THEOREM G10 == O6!l(a, b) BY DEF a, b
THEOREM G11 == Ap2(O7!1!@) BY DEF a, b, Ap2
THEOREM G12 == O7!1!(a, b) /\ ~O7!1!(b, a) BY DEF a, b
THEOREM G13 == Ap2(O6!l) BY DEF a, b, Ap2
THEOREM G15 == O7!:!G(b, a)!3 = a /\ O7!:!G(b, a)!4 = b BY DEF a, b
THEOREM G16 == O5(a)!l(a, b)!2!1 = <<a, a>> BY DEF a, b
====
nostderr: status:failed
