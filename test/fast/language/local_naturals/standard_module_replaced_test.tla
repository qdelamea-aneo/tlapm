---- MODULE standard_module_replaced_test ----
(* The built-in module Integers does not stand on the module Naturals of this
   directory, so there would be two meanings of +.  *)
EXTENDS Integers, TLAPS
---- MODULE M ----
EXTENDS Naturals
THEOREM T == 1 + 1 = 1
  BY DEF +
====
I == INSTANCE M
THEOREM FALSE
<1>1. 1 + 1 = 2
  OBVIOUS
<1> QED BY <1>1, I!T
====
result: 3
stderr: stands on the +standard module Naturals
nostderr: status:proved
