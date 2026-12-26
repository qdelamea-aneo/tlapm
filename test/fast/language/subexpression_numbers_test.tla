---- MODULE subexpression_numbers_test ----
(* The meaning of D!n for each form of expression D, which has to be the same
   for the two parsers. *)
EXTENDS TLAPS, Naturals

VARIABLES x, y
CONSTANT Op(_, _), P(_)

Apply == Op(1, 2)
Infix == 1 + 2
Conj == /\ P(1)
        /\ P(2)
Cond == IF P(1) THEN 2 ELSE 3
Enum == {1, 2}
Tup == <<1, 2>>
Prod == Nat \X BOOLEAN
Bound == \A i \in Nat, j \in BOOLEAN : P(i)
Filter == {i \in Nat : P(i)}
Image == {P(i) : i \in Nat}
Fun == [i \in Nat |-> P(i)]
Pick == CHOOSE i \in Nat : P(i)
Funs == [Nat -> BOOLEAN]
Call == Fun[7]
Rec == [a |-> 1, b |-> 2]
Recs == [a : Nat, b : BOOLEAN]
Field == Rec.b
Update == [Rec EXCEPT !.a = 3]
Updates == [Rec EXCEPT !.a = 3, !.b = 4, !.a = 5]
Nested == [[Rec EXCEPT !.a = 3] EXCEPT !.b = 4, !.a = 5]
Act == [x' = 1]_y
BoxAct == [][x' = 1]_y
DiaAct == <><<x' = 1>>_y
Box == [](x = 1)
Fairness == WF_y(x' = 1)
Prime == x'

THEOREM Apply!1 = 1 /\ Apply!2 = 2 OBVIOUS
THEOREM Infix!1 = 1 /\ Infix!2 = 2 OBVIOUS
THEOREM (Conj!1 <=> P(1)) /\ (Conj!2 <=> P(2)) OBVIOUS
THEOREM (Cond!1 <=> P(1)) /\ Cond!2 = 2 /\ Cond!3 = 3 OBVIOUS
THEOREM Enum!1 = 1 /\ Enum!2 = 2 OBVIOUS
THEOREM Tup!1 = 1 /\ Tup!2 = 2 OBVIOUS
THEOREM Prod!1 = Nat /\ Prod!2 = BOOLEAN OBVIOUS
THEOREM Bound!1 = Nat /\ Bound!2 = BOOLEAN OBVIOUS
THEOREM Bound!(5, 6) <=> P(5) OBVIOUS
THEOREM Filter!1 = Nat /\ (Filter!(5) <=> P(5)) OBVIOUS
THEOREM Image!1 = Nat /\ (Image!(5) <=> P(5)) OBVIOUS
THEOREM Fun!1 = Nat /\ (Fun!(5) <=> P(5)) OBVIOUS
THEOREM Pick!1 = Nat /\ (Pick!(5) <=> P(5)) OBVIOUS
THEOREM Funs!1 = Nat /\ Funs!2 = BOOLEAN OBVIOUS
THEOREM Call!1 = Fun /\ Call!2 = 7 OBVIOUS
THEOREM Rec!1 = 1 /\ Rec!2 = 2 OBVIOUS
THEOREM Recs!1 = Nat /\ Recs!2 = BOOLEAN OBVIOUS
THEOREM Field!1 = Rec /\ Field!2 = "b" OBVIOUS
THEOREM Update!1 = Rec /\ Updates!1 = Rec /\ Nested!1 = Update BY DEF Update
THEOREM (Act!1 <=> x' = 1) /\ Act!2 = y OBVIOUS
THEOREM BoxAct!1 <=> (x' = 1 \/ y' = y) OBVIOUS
THEOREM (BoxAct!1!1 <=> x' = 1) /\ BoxAct!1!2 = y OBVIOUS
THEOREM DiaAct!1 <=> (x' = 1 /\ y' # y) OBVIOUS
THEOREM (DiaAct!1!1 <=> x' = 1) /\ DiaAct!1!2 = y OBVIOUS
THEOREM Box!1 <=> x = 1 OBVIOUS
THEOREM Fairness!1 = y /\ (Fairness!2 <=> x' = 1) OBVIOUS
THEOREM Prime!1 = x OBVIOUS
====
