---- MODULE local_standard_module_stest ----
(* The module Naturals of this directory defines a + b == a.  With SANY, tlapm
   replaced it by its own definition of the standard module. *)
EXTENDS Naturals
THEOREM 1 + 1 = 2
BY DEF +
====
