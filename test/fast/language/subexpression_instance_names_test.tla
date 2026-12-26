---- MODULE subexpression_instance_names_test ----
(* Subexpressions of an instantiated module, of which the parameters and the
   chosen bound variables have the names of the substitutes. *)
EXTENDS TLAPS, Integers
---- MODULE Inner ----
CONSTANTS S, x
A == {a \in S : a = x}
B(p) == p = x
C == \A a \in S : lab(a) :: a = x /\ LET q == a IN q = x
D == \A a : \E b : <<a, b, x>> = 0
====
CONSTANT S
a == 4
b == 5
p == 6
q == 7
I == INSTANCE Inner WITH x <- a
Ib == INSTANCE Inner WITH x <- b
Ip == INSTANCE Inner WITH x <- p
Iq == INSTANCE Inner WITH x <- q
Ap(F(_, _), u, v) == F(u, v)
THEOREM I!A!(4) /\ ~ I!A!(3)
  BY DEF a
THEOREM Ip!B(6)!2 = 6 /\ Ip!B(3)!1 = 3
  BY DEF p
THEOREM I!C!lab(4) /\ ~ I!C!lab(5)
  BY DEF a
THEOREM Iq!C!lab(7) /\ ~ Iq!C!lab(5)
  BY DEF q
THEOREM Ap(Ib!D!@!@, 1, 2) = (<<1, 2, 5>> = 0)
  BY DEF b, Ap
THEOREM \A u : I!C!lab(u)!2!1 <=> u = 4
  BY DEF a
====
nostderr: status:failed
