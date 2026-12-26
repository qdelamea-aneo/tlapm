---- MODULE leibniz_operator_parameter_test ----
(* Definitions with operator parameters are Leibniz in the arguments to which
   the operators are applied, if the operators that are passed are Leibniz.
   All the definitions are hidden. *)
EXTENDS Integers, TLAPS

---- MODULE M ----
VARIABLE v
Same(u) == u
AddV(u) == <<u, v>>
Ap(op(_), a) == op(a)
Ok(a) == Ap(Same, a)
====

---- MODULE N ----
CONSTANTS a, b, F(_)
G(c) == F(c)
THEOREM L == a = b => G(a) = G(b)
OBVIOUS
====

CONSTANT S
VARIABLES x, y

Id(u) == u
Pr(u) == u'
AddY(u) == <<u, y>>
Ap(op(_), a) == op(a)
Ap2(op(_,_), a, b) == op(a, b)
Nest(op(_), a) == Ap(op, a)
Nest3(op(_), a) == Nest(LAMBDA u : Ap(op, u), a)
Two(f(_), g(_), a, b) == <<f(a), g(b)>>
Sw(f(_), g(_), a, b) == Two(g, f, a, b)

(* a builtin operator *)
Sum(a, b) == Ap2(+, a, b)
THEOREM Sum(x, y)' = Sum(x', y')  OBVIOUS
THEOREM ASSUME x' = x PROVE Sum(x, 1)' = Sum(x, 1)  OBVIOUS

(* names and LAMBDA, through several definitions *)
D1(a) == Nest(Id, a)
D2(a) == Nest3(LAMBDA u : {u}, a)
THEOREM ASSUME x = y PROVE D1(x) = D1(y)  OBVIOUS
THEOREM ASSUME x = y PROVE D2(x) = D2(y)  OBVIOUS
THEOREM D1(x)' = D1(x')  OBVIOUS
THEOREM D2(x)' = D2(x')  OBVIOUS
THEOREM ASSUME x = y PROVE Nest(AddY, x) = Nest(AddY, y)  OBVIOUS

(* only the operator that is applied to the argument matters *)
D3(a) == Sw(Pr, Id, a, 0)
THEOREM ASSUME x = y PROVE D3(x) = D3(y)  OBVIOUS

(* the argument is mentioned by the operator that is passed *)
D4(a) == Ap(LAMBDA u : u' = a, 1)
THEOREM ASSUME x = y PROVE D4(x) = D4(y)  OBVIOUS

(* a constant operator that is declared *)
THEOREM ASSUME NEW O(_), x = y PROVE Nest(O, x) = Nest(O, y)  OBVIOUS
THEOREM ASSUME NEW O(_) PROVE Nest(O, x)' = Nest(O, x')  OBVIOUS

(* LET *)
L1(op(_), a) == LET H(q(_), u) == q(u) IN H(op, a)
L2(op(_), a) == LET H(u) == op(u) IN Ap(H, a)
L3(a) == LET H(q(_)) == q(a) IN H(Id)
THEOREM ASSUME x = y PROVE L1(Id, x) = L1(Id, y)  OBVIOUS
THEOREM ASSUME x = y PROVE L2(Id, x) = L2(Id, y)  OBVIOUS
THEOREM ASSUME x = y PROVE L3(x) = L3(y)  OBVIOUS

(* instances *)
I == INSTANCE M WITH v <- y
D5(a) == Ap(I!Same, a)
D6(a) == I!Ap(I!AddV, a)
THEOREM ASSUME x = y PROVE D5(x) = D5(y)  OBVIOUS
THEOREM ASSUME x = y PROVE D6(x) = D6(y)  OBVIOUS
THEOREM ASSUME x = y PROVE I!Ok(x) = I!Ok(y)  OBVIOUS

J == INSTANCE N WITH a <- x, b <- y, F <- D2
THEOREM ASSUME x = y PROVE D2(x) = D2(y)  BY J!L DEF J!G
====
stderr: All [0-9]+ obligations proved
nostderr: obligations failed
