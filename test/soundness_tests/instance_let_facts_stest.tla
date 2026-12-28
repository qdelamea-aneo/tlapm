---- MODULE instance_let_facts_stest ----
(* L!H is 2 = 1: its c is the one of the INSTANCE, not the c of this module. *)
CONSTANT c
THEOREM c = 1 => LET L == INSTANCE LetFactsModule WITH c <- 2 IN L!H
  OBVIOUS
====
