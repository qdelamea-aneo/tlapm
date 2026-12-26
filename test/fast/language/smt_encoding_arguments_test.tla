---- MODULE smt_encoding_arguments_test ----
(* The arguments that the SMT encoding gives to functions of several
   arguments, and to functions, sets and CHOOSE that mention bound variables. *)
EXTENDS TLAPS
CONSTANT d
A == [x \in {1, 2}, y \in {3} |-> <<y, x, d>>]
THEOREM A[2, 3] = <<3, 2, d>>
  BY SMT DEF A
THEOREM \A c : [x, y \in {1}, z \in {4} |-> <<z, c, x>>][1, 1, 4] = <<4, c, 1>>
  BY SMT
THEOREM \A c : [A EXCEPT ![1, 3] = c][2, 3] = <<3, 2, d>>
  BY SMT DEF A
THEOREM \A y, z : \E f : f = [u \in {1} |-> <<y, z>>] /\ f[1] = <<y, z>>
  BY SMT
THEOREM (\A y, z : [u \in {1} |-> <<y, z>>] = d) =>
        (\A z, y : [u \in {1} |-> <<z, y>>] = d)
  BY SMT
THEOREM \A y, z : y = z => {u \in {y, z} : u = y} = {u \in {z, y} : u = z}
  BY SMT
THEOREM \A y, z : (CHOOSE u : u = <<y, z>>) = <<y, z>>
  BY SMT
THEOREM [a_b |-> 1, c |-> 2].c = 2 /\ [a |-> 1, b_c |-> 2].b_c = 2
  BY SMT
THEOREM "a|b" # "a b" /\ "a\"b" # "a'b"
  BY SMT
THEOREM "a\"b" # "a'b"
  BY Zenon
====
nostderr: status:failed
