---- MODULE instance_operator_leibniz_let_test ----

\* An operator with a LET whose value depends only on the value of its
\* argument can replace an operator of a constant module, also when it has a
\* prime that does not apply to the argument.
---- MODULE M ----
CONSTANTS a, b, F(_)
THEOREM L == a = b => F(a) = F(b)
OBVIOUS
====

VARIABLES x, y

I == INSTANCE M WITH a <- x, b <- y,
                     F <- LAMBDA u : LET t == u
                                         s(w) == <<w, t>>
                                     IN  <<s(1), t>>
J == INSTANCE M WITH a <- x, b <- y,
                     F <- LAMBDA u : LET t(v, w) == <<v', w>> IN t(y, u)

THEOREM x = y => <<<<1, x>>, x>> = <<<<1, y>>, y>>
BY I!L

THEOREM x = y => <<y', x>> = <<y', y>>
BY J!L

====
stderr: All 5 obligations proved
