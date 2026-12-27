---- MODULE instance_let_facts_test ----
(* The assumptions and theorems of an INSTANCE in a LET, in the body of the LET
   and in the definitions that come after the INSTANCE. *)
EXTENDS TLAPS
CONSTANT c
A(d) == LET L == INSTANCE instance_let_facts_module WITH c <- d IN <<L!H, 0>>
THEOREM A(2) = <<FALSE, 0>> /\ A(1) = <<TRUE, 0>>
  BY DEF A
THEOREM A(2)!1!1 = FALSE
  OBVIOUS
THEOREM LET L == INSTANCE instance_let_facts_module IN L!H <=> c = 1
  OBVIOUS
THEOREM \A x : LET L == INSTANCE instance_let_facts_module WITH c <- x IN L!T <=> <<x, 1>> = <<x, 2>>
  OBVIOUS
THEOREM LET L == INSTANCE instance_let_facts_module WITH c <- 1
            u == L!U
        IN  u <=> <<1, 1>> = <<1, 2>>
  OBVIOUS
B(x) == LET L(p, q) == INSTANCE instance_let_facts_module WITH c <- <<p, x, q>>
        IN  L(3, 4)!T
THEOREM B(5) <=> <<<<3, 5, 4>>, 1>> = <<<<3, 5, 4>>, 2>>
  BY DEF B
THEOREM B(5)!1 <=> <<<<3, 5, 4>>, 1>> = <<<<3, 5, 4>>, 2>>
  OBVIOUS
====
nostderr: status:failed
