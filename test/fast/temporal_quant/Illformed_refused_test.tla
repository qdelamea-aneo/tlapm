---- MODULE Illformed_refused_test ----
(* Applications that are not TLA+ expressions: a formula is passed where
   an operator is expected, so that expanding the definitions applies a
   constant, an equation, a variable or an operator with another arity to
   arguments.  tlapm's parser does not check the arity of operator
   arguments (SANY rejects the module).  The rules must refuse a formula
   that has no meaning.  Each theorem below has exactly one obligation,
   which must fail. *)
EXTENDS Integers, TLAPS
VARIABLES x, y
CONSTANT Op(_)
Ap1(F(_), a) == F(a)
Ap2(F(_, _), a) == F(a, a)
D0 == TRUE
D1 == x = 0

(* TRUE(h) *)
THEOREM T1 == ASSUME NEW VARIABLE v, [](Ap1(D0, v)) PROVE \EE h : [](Ap1(D0, h))
BY EEIntro

(* =(x, 0, v) *)
THEOREM T2 == ASSUME NEW VARIABLE v, \AA h : [](Ap1(D1, h)) PROVE [](Ap1(D1, v))
BY AAElim

(* Op(h, h) for an operator Op with one parameter *)
THEOREM T3 == ASSUME NEW VARIABLE v, [](Ap2(Op, v) = 0) PROVE \EE h : [](Ap2(Op, h) = 0)
BY EEIntro

(* y(h) for a variable y *)
THEOREM T4 == ASSUME NEW VARIABLE v, [](Ap1(y, v) = 0) PROVE \EE h : [](Ap1(y, h) = 0)
BY EEIntro

(* the same in an axiom of the library *)
THEOREM T5 == \AA v : \EE h, t :
   h = Ap1(D0, 0) /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>> /\ [](v = t[h])
BY EETrace
====
parser: tlapm
stderr: 5/[0-9]+ obligations failed
