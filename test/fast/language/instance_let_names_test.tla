---- MODULE instance_let_names_test ----
(* The names in the definitions that an INSTANCE in a LET adds are those of the
   instantiated module, also if this one has other definitions with these names,
   or none. *)
EXTENDS TLAPS, Naturals
Q == 8
L == 9
N == 10
r == 11
THEOREM (LET J == INSTANCE instance_let_names_module WITH c <- 1 IN J!E) = <<TRUE, 5>>
  OBVIOUS
THEOREM ASSUME NEW d, d # 1
        PROVE  (LET J(e) == INSTANCE instance_let_names_module WITH c <- e IN J(d)!F(4)) = 0
  OBVIOUS
THEOREM (LET J == INSTANCE instance_let_names_module WITH c <- 3 IN J!G) = <<1, 1, <<6, 3>>>>
  OBVIOUS
THEOREM (LET J == INSTANCE instance_let_names_module WITH c <- 3 IN J!r = J!W[1])
  OBVIOUS
THEOREM (LET J == INSTANCE instance_let_names_module WITH c <- 3
             K == INSTANCE instance_let_names_module WITH c <- J!G
         IN  <<J!G, K!G>>) = <<<<1, 1, <<6, 3>>>>, <<1, 1, <<6, <<1, 1, <<6, 3>>>>>>>>>>
  OBVIOUS
====
nostderr: status:failed
