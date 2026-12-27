---- MODULE subexpression_expanded_call_test ----
(* The arguments of a call that TLAPM replaces by the definition of the operator
   have a number, if they have the same one in the definition. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
LOCAL a ++ b == <<a, b>>
LOCAL K(x) == x ++ 9
L(w) == LET M(v) == K(v)
            N == K(8)
        IN  <<K(w), 2>>
G(Op(_)) == <<1 ++ 2, K(3), Op(4), 5 + 6, lab :: 8>>
====
---- MODULE Outer ----
EXTENDS Inner
THEOREM G(LAMBDA u : u + 1)!1!1 = 1 /\ G(LAMBDA u : u + 1)!1!>> = 2
  OBVIOUS
THEOREM G(LAMBDA u : u + 1)!2 = <<3, 9>> /\ G(LAMBDA u : u + 1)!2!1 = 3
  OBVIOUS
THEOREM G(LAMBDA u : u + 1)!3 = 5 /\ G(LAMBDA u : u + 1)!3!1 = 4
  OBVIOUS
THEOREM G(LAMBDA u : u + 1)!4!2 = 6 /\ G(LAMBDA u : u + 1)!lab = 8
  OBVIOUS
THEOREM L(3)!:!M(4) = <<4, 9>> /\ L(3)!:!M(4)!1 = 4
  OBVIOUS
THEOREM L(3)!:!N = <<8, 9>> /\ L(3)!:!N!1 = 8 /\ L(3)!1!1!1 = 3
  OBVIOUS
====
====
nostderr: status:failed
