---- MODULE subexpression_let_label_test ----
(* D!lab is the label in the body of a LET, and not one with the same name in
   its definitions.  D!:!op!lab is a label of the definition op. *)
EXTENDS TLAPS
A == LET b == lab :: 1 = 2 IN b \/ (lab :: 1 = 1)
B == LET F(x) == lab :: x = 1 IN lab :: F(1)
C == LET z(p) == lab :: p = 1 IN \A q \in {2} : lab(q) :: q = 2
D == LET y == z :: 1 = 2
         z == 1 = 1
     IN y \/ z
E == la :: LET y == lab :: 1 = 2 IN lab :: 1 = 1
THEOREM A!lab OBVIOUS
THEOREM ~A!:!b!lab OBVIOUS
THEOREM B!lab BY DEF B
THEOREM C!lab(2) OBVIOUS
THEOREM D!:!z OBVIOUS
THEOREM E!la!lab OBVIOUS
====
stderr: All 6 obligations proved
