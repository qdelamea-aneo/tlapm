---- MODULE large_number_test ----
(* Some back-ends write numbers in unary notation: tlapm stopped with "Stack
   overflow" or "Fun.Finally_raised", and the other theorems were lost. *)
EXTENDS Integers, TLAPS
THEOREM 1099511627775 = 1099511627776
  OBVIOUS
THEOREM 1099511627775 # 1099511627776
  OBVIOUS
THEOREM 1 + 1 = 2
  OBVIOUS
====
stderr: 1/3 obligations failed
nostderr: Stack overflow
nostderr: Finally_raised
