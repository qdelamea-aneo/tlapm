---- MODULE set_equality_rewrite_stest ----
(* The rewriting of --debug rw replaced an equality to prove by an
   inclusion. *)
EXTENDS TLAPS, Integers
THEOREM {1} = {1, 2}
  BY Z3
====
flags: --debug rw
