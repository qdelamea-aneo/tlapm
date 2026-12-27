---- MODULE operator_names_test ----
(* Operators with several names, as (+) and \oplus, in instances, as parameters
   and as constants. *)
EXTENDS TLAPS
---- MODULE M ----
CONSTANT _\geq_
a \oplus b == <<a, b>>
a !! b == {a, b}
D(_\leq_) == 1 \leq 2
E == 1 \geq 2
F == <<1 \oplus 2, 1 !! 2>>
G == 1 !! 2
====
R(a, b) == a = b
I == INSTANCE M WITH \geq <- R
THEOREM I!\oplus(1, 2) = <<1, 2>>
  BY DEF I!\oplus
THEOREM I!E = (1 = 2)
  BY DEF I!E, R
THEOREM I!F!1 = <<1, 2>>
  BY DEF I!(+)
THEOREM I!F!2 = I!G
  BY DEF I!G
THEOREM I!D(R) = (1 = 2)
  BY DEF I!D, R
THEOREM I!D(I!\oplus) = <<1, 2>>
  BY DEF I!D, I!\oplus
THEOREM ASSUME NEW CONSTANT _\geq_, 1 \geq 2 PROVE 1 \geq 2
  OBVIOUS
====
nostderr: status:failed
