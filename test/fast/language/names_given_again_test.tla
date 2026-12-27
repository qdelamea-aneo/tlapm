---- MODULE names_given_again_test ----
(* The name of an assumption or theorem can be used again for another one,
   also if the first one comes from an instance.  It keeps its meaning (SANY
   warns). *)
EXTENDS TLAPS
---- MODULE M ----
CONSTANT c
ASSUME H == c = 1
T == <<c>>
====
INSTANCE M WITH c <- 1
THEOREM H == T = <<1>>
  BY DEF T
ASSUME H == 2 = 2
THEOREM H <=> (1 = 1)
  BY DEF H
THEOREM L == <<1>> = <<1>>
  OBVIOUS
CONSTANT e
(* also within the proof of the second theorem *)
THEOREM L == <<e>> = <<e>>
<1>1. L!1 = <<1>>
  OBVIOUS
<1> QED
  OBVIOUS
====
nostderr: status:failed
