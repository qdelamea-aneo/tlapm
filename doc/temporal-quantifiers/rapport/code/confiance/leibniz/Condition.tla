---- MODULE Condition ----
EXTENDS Integers, TLAPS
VARIABLES x, y
Ap(op(_), a) == op(a)
Double(a)    == Ap(LAMBDA u : u + u, a)
Peut(a)      == Ap(LAMBDA u : ENABLED (x' = x /\ u' = 0), a)
THEOREM A == ASSUME x = y PROVE Double(x) = Double(y) OBVIOUS
THEOREM B == ASSUME x = y PROVE Peut(x) = Peut(y) OBVIOUS
THEOREM C == ASSUME NEW O(_), x = y PROVE Ap(O, x) = Ap(O, y) OBVIOUS
THEOREM D == ASSUME NEW STATE O(_), x = y PROVE Ap(O, x) = Ap(O, y) OBVIOUS
====
