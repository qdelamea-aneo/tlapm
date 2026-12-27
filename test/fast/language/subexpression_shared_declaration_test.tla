---- MODULE subexpression_shared_declaration_test ----
(* Parts of definitions of a submodule that extends the same module as the
   enclosing one.  The instance K replaces the constant that they share. *)
EXTENDS NamesConstant, TLAPS
D == <<P, c>>
---- MODULE U ----
EXTENDS NamesConstant
F(z) == <<P, c, z, D>>
G == <<F(8), D>>
THEOREM F(1)!2 = c /\ G!2 = D
  OBVIOUS
THEOREM T == <<c, 3>> = <<c, 3>>
  OBVIOUS
====
J == INSTANCE U
K(a) == INSTANCE U WITH c <- a
THEOREM J!F(9)!2 = c /\ J!F(9)!3 = 9 /\ J!G!2 = D /\ J!G!1!1 = 8
  OBVIOUS
THEOREM J!F(9)!1 = P
  BY DEF P, J!P
THEOREM K(5)!F(9)!2 = 5 /\ K(5)!F(9)!3 = 9 /\ K(5)!G!1!1 = 8
  OBVIOUS
THEOREM K(5)!F(9)!1 = <<5>> /\ K(5)!G!2 = <<<<5>>, 5>>
  BY DEF P, K!P, D
THEOREM J!T!1 = <<c, 3>>
  OBVIOUS
====
nostderr: status:failed
