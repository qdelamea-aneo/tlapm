---- MODULE subexpression_recursive_function_test ----
(* The parts of a recursive function are those of [x \in S |-> e], where e
   mentions the function by its name. *)
EXTENDS Naturals, TLAPS
f[x \in {1, 2}, y \in {5}] == <<IF x = 1 THEN 7 ELSE lab(x, y) :: f[1, y], x>>
THEOREM f!(2, 5)!1 = f[1, 5] /\ f!(1, 5)!2 = 1 /\ f!2 = {5}
  OBVIOUS
THEOREM f!lab(2, 5) = f[1, 5]
  OBVIOUS
F(k) ==
  LET h == 9
      g[x \in {1, 2}] == <<IF x = k THEN h ELSE g[1], x>>
  IN  g[2]
THEOREM F(1)!:!g!(2)!2 = 2 /\ F(1)!:!g!(1)!1 = 9 /\ F(1)!:!g!1 = {1, 2}
  OBVIOUS
THEOREM F(1)!:!g!(2)!1 = F(1)!:!g[1]
  OBVIOUS
---- MODULE Inner ----
CONSTANT c
r[x \in {1, 2}] == <<IF x = 1 THEN c ELSE r[1], x>>
H == LET s[x \in {1, 2}] == <<IF x = 1 THEN c ELSE s[1], x>> IN s
====
r == [x \in {1, 2} |-> 8]
s == r
I(p) == INSTANCE Inner WITH c <- p
J == INSTANCE Inner WITH c <- 3
THEOREM I(3)!r!(2)!1 = I(3)!r[1] /\ I(3)!r!(1)!1 = 3 /\ I(3)!r!1 = {1, 2}
  OBVIOUS
THEOREM J!r!(2)!1 = J!r[1] /\ J!r!(1)!1 = 3
  OBVIOUS
THEOREM J!H!:!s!(2)!1 = J!H!:!s[1] /\ I(3)!H!:!s!(1)!1 = 3
  OBVIOUS
====
nostderr: status:failed
